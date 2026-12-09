import Pow2Range.Mask

/-! Kernel evaluation of `blockOK` on blocks 0–11 (one module per 12 blocks, imported in a chain so that they build one after another). -/

namespace Pow2Squarefree

theorem blk0 : blockOK (11430 + 0 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk1 : blockOK (11430 + 1 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk2 : blockOK (11430 + 2 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk3 : blockOK (11430 + 3 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk4 : blockOK (11430 + 4 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk5 : blockOK (11430 + 5 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk6 : blockOK (11430 + 6 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk7 : blockOK (11430 + 7 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk8 : blockOK (11430 + 8 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk9 : blockOK (11430 + 9 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk10 : blockOK (11430 + 10 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk11 : blockOK (11430 + 11 * 1048576) 1048576 10000 = true := by decide +kernel

end Pow2Squarefree
