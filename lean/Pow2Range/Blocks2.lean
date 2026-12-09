import Pow2Range.Blocks1

/-! Kernel evaluation of `blockOK` on blocks 24–35 (one module per 12 blocks, imported in a chain so that they build one after another). -/

namespace Pow2Squarefree

theorem blk24 : blockOK (11430 + 24 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk25 : blockOK (11430 + 25 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk26 : blockOK (11430 + 26 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk27 : blockOK (11430 + 27 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk28 : blockOK (11430 + 28 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk29 : blockOK (11430 + 29 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk30 : blockOK (11430 + 30 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk31 : blockOK (11430 + 31 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk32 : blockOK (11430 + 32 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk33 : blockOK (11430 + 33 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk34 : blockOK (11430 + 34 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk35 : blockOK (11430 + 35 * 1048576) 1048576 10000 = true := by decide +kernel

end Pow2Squarefree
