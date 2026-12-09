import Pow2Range.Blocks3

/-! Kernel evaluation of `blockOK` on blocks 48–59 (one module per 12 blocks, imported in a chain so that they build one after another). -/

namespace Pow2Squarefree

theorem blk48 : blockOK (11430 + 48 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk49 : blockOK (11430 + 49 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk50 : blockOK (11430 + 50 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk51 : blockOK (11430 + 51 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk52 : blockOK (11430 + 52 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk53 : blockOK (11430 + 53 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk54 : blockOK (11430 + 54 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk55 : blockOK (11430 + 55 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk56 : blockOK (11430 + 56 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk57 : blockOK (11430 + 57 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk58 : blockOK (11430 + 58 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk59 : blockOK (11430 + 59 * 1048576) 1048576 10000 = true := by decide +kernel

end Pow2Squarefree
