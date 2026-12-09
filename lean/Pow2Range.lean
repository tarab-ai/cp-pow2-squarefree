import Pow2Range.Blocks7

/-!
# The computation up to `10^8`

* `H_range`: `H` holds on `(11429, 10^8]`, from the 96 kernel-checked blocks;
* `agree_1e8`: **Theorem 2**: on the squarefree numbers in `[1, 10^8]`, `SLose` and `L*` agree;
* `main_1e8`: **Corollary 5**, first statement: `L = L*` if and only if `H(10^8)`.
-/

namespace Pow2Squarefree

theorem blocks_ok (i : ℕ) (hi : i < 95) :
    blockOK (11430 + i * 1048576) 1048576 10000 = true := by
  interval_cases i
  exacts [blk0, blk1, blk2, blk3, blk4, blk5, blk6, blk7, blk8, blk9, blk10, blk11, blk12, blk13, blk14, blk15, blk16, blk17, blk18, blk19, blk20, blk21, blk22, blk23, blk24, blk25, blk26, blk27, blk28, blk29, blk30, blk31, blk32, blk33, blk34, blk35, blk36, blk37, blk38, blk39, blk40, blk41, blk42, blk43, blk44, blk45, blk46, blk47, blk48, blk49, blk50, blk51, blk52, blk53, blk54, blk55, blk56, blk57, blk58, blk59, blk60, blk61, blk62, blk63, blk64, blk65, blk66, blk67, blk68, blk69, blk70, blk71, blk72, blk73, blk74, blk75, blk76, blk77, blk78, blk79, blk80, blk81, blk82, blk83, blk84, blk85, blk86, blk87, blk88, blk89, blk90, blk91, blk92, blk93, blk94]

/-- `H` on `(11429, 10^8]`: every squarefree `x` there with `x ≢ 1 (mod 3)` has a move into
`L*`. -/
theorem H_range (x : ℕ) (h1 : 11429 < x) (h2 : x ≤ 10 ^ 8) (hsq : Squarefree x)
    (h3 : x % 3 ≠ 1) : ∃ k m, 0 < m ∧ m + 2 ^ k = x ∧ Lstar m := by
  by_cases hlast : 99626150 ≤ x
  · exact blockOK_sound 99626150 373851 blk95 (by norm_num) (by norm_num) x hlast
      (by omega) hsq h3
  · obtain ⟨i, hi⟩ : ∃ i, i = (x - 11430) / 1048576 := ⟨_, rfl⟩
    exact blockOK_sound _ _ (blocks_ok i (by omega)) (by omega) (by omega) x (by omega)
      (by omega) hsq h3

/-- If `SLose` and `L*` agree on `[1, B]` (`B ≥ 11429`) and `H` holds on `(B, C]`, then they
agree on `[1, C]`. (The induction of `main`, cut off at `C`.) -/
theorem agree_of_Hrange (B C : ℕ) (hB : 11429 ≤ B)
    (hlow : ∀ x, 0 < x → x ≤ B → Squarefree x → (SLose x ↔ Lstar x))
    (hH : ∀ x, B < x → x ≤ C → Squarefree x → x % 3 ≠ 1 →
      ∃ k m, 0 < m ∧ m + 2 ^ k = x ∧ Lstar m) :
    ∀ x, 0 < x → x ≤ C → Squarefree x → (SLose x ↔ Lstar x) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro hx hxC hsq
  by_cases hxB : x ≤ B
  · exact hlow x hx hxB hsq
  push Not at hxB
  have hxE : x ∉ E := fun h => by have := (E_facts x h).2.1; omega
  unfold SLose
  rw [lose_iff]
  by_cases h1 : x % 3 = 1
  · by_cases hW : W x
    · obtain ⟨e, he, k, hek⟩ := hW
      have he0 := (E_facts e he).1
      have hlt : e < x := by have := Nat.one_le_two_pow (n := k); omega
      have hsl : SLose e := (ih e hlt he0 (by omega) (E_sq e he)).2 ⟨E_sq e he, Or.inr he⟩
      constructor
      · intro hall
        exact (hall e hlt ⟨k, he0, E_sq e he, hek⟩ hsl).elim
      · rintro ⟨-, h | h⟩
        · exact absurd ⟨e, he, k, hek⟩ h.2
        · exact absurd h hxE
    · have hL : Lstar x := ⟨hsq, Or.inl ⟨h1, hW⟩⟩
      refine ⟨fun _ => hL, fun _ m hm ⟨k, hm0, hmsq, hmk⟩ hlm => ?_⟩
      have hm3 : m % 3 ≠ 1 := by rcases two_pow_mod3 k with hk | hk <;> omega
      have hmE : m ∉ E := fun h => hW ⟨m, h, k, hmk⟩
      have := (ih m hm hm0 (by omega) hmsq).1 hlm
      rcases this.2 with h | h
      · exact hm3 h.1
      · exact hmE h
  · have hnL : ¬ Lstar x := by
      rintro ⟨-, h | h⟩
      · exact h1 h.1
      · exact hxE h
    obtain ⟨k, m, hm0, hmk, hLm⟩ := hH x hxB hxC hsq h1
    have hlt : m < x := by have := Nat.one_le_two_pow (n := k); omega
    have hsl : SLose m := (ih m hlt hm0 (by omega) hLm.1).2 hLm
    constructor
    · intro hall; exact (hall m hlt ⟨k, hm0, hLm.1, hmk⟩ hsl).elim
    · intro h; exact absurd h hnL

/-- **Theorem 2.** On the squarefree numbers in `[1, 10^8]` the losing positions are exactly
the elements of `L*`. -/
theorem agree_1e8 (x : ℕ) (hx : 0 < x) (hxB : x ≤ 10 ^ 8) (hsq : Squarefree x) :
    SLose x ↔ Lstar x :=
  agree_of_Hrange 11429 (10 ^ 8) le_rfl agree_11429
    (fun x h1 h2 hsq h3 => H_range x h1 h2 hsq h3) x hx hxB hsq

/-- **Corollary 5** (first statement). `L = L*` if and only if `H(10^8)`. -/
theorem main_1e8 : H (10 ^ 8) ↔ ∀ x, 0 < x → Squarefree x → (SLose x ↔ Lstar x) :=
  main (10 ^ 8) (by norm_num) agree_1e8

end Pow2Squarefree

#print axioms Pow2Squarefree.agree_1e8
#print axioms Pow2Squarefree.main_1e8
