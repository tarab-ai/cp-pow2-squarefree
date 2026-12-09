import Pow2Range.Blocks0

/-! Kernel evaluation of `blockOK` on blocks 12–23 (one module per 12 blocks, imported in a chain so that they build one after another). -/

namespace Pow2Squarefree

theorem blk12 : blockOK (11430 + 12 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk13 : blockOK (11430 + 13 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk14 : blockOK (11430 + 14 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk15 : blockOK (11430 + 15 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk16 : blockOK (11430 + 16 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk17 : blockOK (11430 + 17 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk18 : blockOK (11430 + 18 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk19 : blockOK (11430 + 19 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk20 : blockOK (11430 + 20 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk21 : blockOK (11430 + 21 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk22 : blockOK (11430 + 22 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk23 : blockOK (11430 + 23 * 1048576) 1048576 10000 = true := by decide +kernel

end Pow2Squarefree
