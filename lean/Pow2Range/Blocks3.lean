import Pow2Range.Blocks2

/-! Kernel evaluation of `blockOK` on blocks 36–47 (one module per 12 blocks, imported in a chain so that they build one after another). -/

namespace Pow2Squarefree

theorem blk36 : blockOK (11430 + 36 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk37 : blockOK (11430 + 37 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk38 : blockOK (11430 + 38 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk39 : blockOK (11430 + 39 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk40 : blockOK (11430 + 40 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk41 : blockOK (11430 + 41 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk42 : blockOK (11430 + 42 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk43 : blockOK (11430 + 43 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk44 : blockOK (11430 + 44 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk45 : blockOK (11430 + 45 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk46 : blockOK (11430 + 46 * 1048576) 1048576 10000 = true := by decide +kernel
theorem blk47 : blockOK (11430 + 47 * 1048576) 1048576 10000 = true := by decide +kernel

end Pow2Squarefree
