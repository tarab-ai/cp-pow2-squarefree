import Pow2Range.Blocks5

/-! Kernel evaluation of `blockOK` on blocks 72–83 (one module per 12 blocks, imported in a chain so that they build one after another). -/

namespace Pow2Squarefree

theorem blk72 : blockOK (11430 + 72 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk73 : blockOK (11430 + 73 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk74 : blockOK (11430 + 74 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk75 : blockOK (11430 + 75 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk76 : blockOK (11430 + 76 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk77 : blockOK (11430 + 77 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk78 : blockOK (11430 + 78 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk79 : blockOK (11430 + 79 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk80 : blockOK (11430 + 80 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk81 : blockOK (11430 + 81 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk82 : blockOK (11430 + 82 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk83 : blockOK (11430 + 83 * 1048576) 1048576 10000 = true := by decide +kernel

end Pow2Squarefree
