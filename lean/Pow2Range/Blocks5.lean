import Pow2Range.Blocks4

/-! Kernel evaluation of `blockOK` on blocks 60–71 (one module per 12 blocks, imported in a chain so that they build one after another). -/

namespace Pow2Squarefree

theorem blk60 : blockOK (11430 + 60 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk61 : blockOK (11430 + 61 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk62 : blockOK (11430 + 62 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk63 : blockOK (11430 + 63 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk64 : blockOK (11430 + 64 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk65 : blockOK (11430 + 65 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk66 : blockOK (11430 + 66 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk67 : blockOK (11430 + 67 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk68 : blockOK (11430 + 68 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk69 : blockOK (11430 + 69 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk70 : blockOK (11430 + 70 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk71 : blockOK (11430 + 71 * 1048576) 1048576 10000 = true := by decide +kernel

end Pow2Squarefree
