package scala.scalanative
package codegen
package llvm

import org.junit.Assert._
import org.junit.Test

class SplitLargeFileTest {
  private implicit val pos: nir.SourcePosition = nir.SourcePosition.NoPosition

  private def method(owner: Int, name: String, size: Int): nir.Defn = {
    implicit val fresh: nir.Fresh = nir.Fresh()
    nir.Defn.Define(
      nir.Attrs.None,
      nir.Global.Member(nir.Global.Top(s"pkg.C$owner"), nir.Sig.Extern(name)),
      nir.Type.Function(Nil, nir.Type.Unit),
      Seq.fill(size)(nir.Inst.Label(fresh(), Nil))
    )
  }

  private val defns =
    for (owner <- 0 until 100; name <- Seq("a", "b"))
      yield method(owner, name, size = 10)

  private def split(defns: Seq[nir.Defn], maxSize: Int) =
    CodeGen.splitLargeFile("pkg", defns, maxSize)

  private def fileOfClass(files: Seq[(String, Seq[nir.Defn])]) =
    files.flatMap {
      case (id, defns) => defns.map(_.name.top -> id)
    }.distinct

  @Test def keepsSmallFiles(): Unit =
    assertEquals(Seq("pkg" -> defns), split(defns, maxSize = 2000))

  @Test def splitsLargeFiles(): Unit = {
    val files = split(defns, maxSize = 500)
    assertTrue(files.size > 1)
    assertEquals(files.size, files.map(_._1).distinct.size)
    assertEquals(defns.size, files.map(_._2.size).sum)
    assertEquals(defns.toSet, files.flatMap(_._2).toSet)
    // The definitions of a class are in the same file
    assertEquals(100, fileOfClass(files).size)
  }

  @Test def editKeepsOtherClassesInPlace(): Unit = {
    val edited = defns :+ method(owner = 0, "c", size = 50)
    assertEquals(
      fileOfClass(split(defns, maxSize = 500)).toSet,
      fileOfClass(split(edited, maxSize = 500)).toSet
    )
  }
}
