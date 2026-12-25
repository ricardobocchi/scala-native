package scala.scalanative
package codegen

import java.lang.ref.SoftReference
import java.nio.file.Path
import java.util.concurrent.atomic.AtomicInteger

import scala.collection.concurrent.TrieMap

/** Finds the generated files whose lowered definitions are known to be the ones
 *  of the previous build in this JVM, without lowering them.
 *
 *  Lowering a method reads its definition and facts about the whole program.
 *  When these facts are the ones of the previous build, the key that
 *  [[IncrementalCodeGenContext]] computed for a file still holds if the file
 *  has the same definitions. Only the layouts and positions of the classes the
 *  file refers to are looked up again. This is the case for most of a program
 *  after a method body was edited: the classes of the libraries are not even
 *  read again, see [[linker.ClassPath]].
 */
private[codegen] class LoweringReuse(config: build.Config, meta: Metadata) {
  import IncrementalCodeGenContext.FileKey
  import LoweringReuse._

  private val workDir = config.workDir.toAbsolutePath()
  private val facts = programFacts(meta)
  private val previous: collection.Map[String, File] =
    states
      .get(workDir)
      .flatMap(ref => Option(ref.get()))
      .filter(_.facts == facts)
      .fold[collection.Map[String, File]](Map.empty)(_.files)
  private val current = new State(facts)

  // As IncrementalCodeGenContext, only the debug metadata has them
  private val withPositions =
    meta.config.sourceLevelDebuggingConfig.enabled

  // Replaced only when every file was generated, see finish
  states.remove(workDir)

  private val reused = new AtomicInteger(0)

  /** The key of the file if lowering `defns` would give the definitions of the
   *  previous build.
   */
  def keyOf(file: String, defns: Seq[nir.Defn]): Option[FileKey] =
    previous
      .get(file)
      .filter(prev => same(prev.defns, defns, withPositions))
      .map { prev =>
        reused.incrementAndGet()
        prev.key
      }

  /** Remembers the key computed for the file with the `defns`, not lowered. */
  def update(file: String, defns: Seq[nir.Defn], key: FileKey): Unit =
    current.files.put(file, new File(defns, key))

  def finish(): Unit = {
    config.logger.debug(
      s"Skipped lowering ${reused.get()} of ${current.files.size} files"
    )
    states.foreach {
      case (dir, ref) => if (ref.get() == null) states.remove(dir)
    }
    states.put(workDir, new SoftReference(current))
  }
}

private[codegen] object LoweringReuse {
  import IncrementalCodeGenContext.positionsKey

  private final class File(
      val defns: Seq[nir.Defn],
      val key: IncrementalCodeGenContext.FileKey
  )
  private final class State(val facts: Seq[Any]) {
    val files = TrieMap.empty[String, File]
  }

  // Soft references: given up when the build runs out of memory
  private val states = TrieMap.empty[Path, SoftReference[State]]

  /* Equal definitions have equal keys. Most are the same instances: only the
   * generated ones and those resolved while linking are new in each build.
   */
  private def same(
      left: Seq[nir.Defn],
      right: Seq[nir.Defn],
      withPositions: Boolean
  ): Boolean =
    left.size == right.size && left.iterator.zip(right.iterator).forall {
      case (left, right) =>
        (left eq right) || left == right &&
          (!withPositions || positionsKey(left) == positionsKey(right))
    }

  /** Everything lowering reads of the program besides the lowered definition.
   *  The rest of `Metadata`, e.g. layouts and method tables, is computed from
   *  what is listed here. Positions are not: they only reach the debug
   *  metadata, and are part of the key of each file.
   */
  private def programFacts(meta: Metadata): Seq[Any] = {
    val analysis = meta.analysis
    // Independent of the order, which may differ between builds
    def unordered(items: Iterator[Any]): (Int, Long) = {
      var count = 0
      var sum = 0L
      items.foreach { item =>
        count += 1
        sum += mix(item.##)
      }
      (count, sum)
    }
    def scopeFacts(info: linker.ScopeInfo): Seq[Any] = Seq(
      info.attrs,
      // Fields are laid out in the order of declaration
      info.members.iterator.collect {
        case field: linker.Field => (field.name, field.ty)
      }.toList,
      unordered(info.calls.iterator),
      unordered(info.responds.iterator)
    )

    val infos = unordered(analysis.infos.valuesIterator.map {
      case info: linker.Class =>
        (
          info.name,
          scopeFacts(info),
          info.parent.map(_.name),
          info.traits.map(_.name),
          info.isModule,
          info.allocated,
          info.isModule && info.isConstantModule(analysis),
          unordered(info.defaultResponds.iterator),
          (info.lambdaDescriptor, info.lambdaImpl)
        )
      case info: linker.Trait =>
        (info.name, scopeFacts(info), info.traits.map(_.name))
      case info: linker.Method =>
        (info.name, info.attrs, info.ty, info.isConcrete)
      case info: linker.Field =>
        (info.name, info.attrs, info.ty, info.isConst, info.init)
      case info => (info.name, "unavailable")
    })

    meta.emissionFacts ++ Seq(
      nir.Versions.current,
      meta.config,
      infos,
      unordered(analysis.references.recursiveSymbols.iterator),
      unordered(analysis.dynimpls.iterator),
      unordered(analysis.dynsigs.iterator),
      unordered(meta.constantLambdas.iterator.map {
        case (impl, desc, cls) => (impl, desc, cls.name)
      }),
      unordered(meta.stackAllocatedLambdas.iterator.map {
        case (method, lambdas) =>
          val classes = lambdas.underlying.iterator.map {
            case (id, cls) => (id, cls.name)
          }
          (method, unordered(classes))
      }),
      unordered(analysis.preprocessorDefinitions.iterator)
    )
  }

  // Finalizer of SplitMix64: spreads the 32 bits of a hash, to be summed
  private def mix(hash: Int): Long = {
    var z = hash.toLong * 0x9e3779b97f4a7c15L
    z = (z ^ (z >>> 30)) * 0xbf58476d1ce4e5b9L
    z = (z ^ (z >>> 27)) * 0x94d049bb133111ebL
    z ^ (z >>> 31)
  }
}
