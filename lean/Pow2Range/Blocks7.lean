import Pow2Range.Blocks6

/-! Kernel evaluation of `blockOK` on blocks 84–95 (one module per 12 blocks, imported in a chain so that they build one after another). -/

namespace Pow2Squarefree

theorem blk84 : blockOK (11430 + 84 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk85 : blockOK (11430 + 85 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk86 : blockOK (11430 + 86 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk87 : blockOK (11430 + 87 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk88 : blockOK (11430 + 88 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk89 : blockOK (11430 + 89 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk90 : blockOK (11430 + 90 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk91 : blockOK (11430 + 91 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk92 : blockOK (11430 + 92 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk93 : blockOK (11430 + 93 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk94 : blockOK (11430 + 94 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk95 : blockOK (99626150) 373851 10000 = true := by decide +kernel

end Pow2Squarefree
