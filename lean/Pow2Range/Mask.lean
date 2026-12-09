import Pow2Squarefree

/-!
# Bitmask check of `H` on a block of integers

`blockOK a L D` computes, with arithmetic on large natural numbers only, whether every
squarefree `x ∈ [a, a + L)` with `x ≢ 1 (mod 3)` has a move `x ↦ x - 2^k`, `k < 14`, into `L*`.
Bit `i` of each mask stands for the number `st + i`, where `st = a - 8192` and the window has
`M = L + 8192` bits (moves go down by at most `2^13 = 8192`).

`blockOK_sound` proves that `blockOK a L 10000 = true` implies this statement when
`a + L ≤ 10^8 + 1`. The masks are evaluated by the kernel (`decide +kernel`) in
`Pow2Range.Blocks*`.
-/

namespace Pow2Squarefree

/-- `r` together with `r` shifted up by `s`. -/
def dbl (r s : ℕ) : ℕ := r ||| (r <<< s)

/-- `2^t` bits set, at the multiples of `m` below `2^t * m`. -/
def repD (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (repD m t) (2 ^ t * m)

/-- The least `i ≥ 0` with `m ∣ st + i`. -/
def resid (m st : ℕ) : ℕ := (m - st % m) % m

/-- On the bits `i < M`: bit `i` is set iff `m ∣ st + i`. -/
def per (m st M : ℕ) : ℕ :=
  if resid m st < M then
    (if M - resid m st ≤ m then 1 <<< resid m st
     else repD m (Nat.log2 ((M - resid m st - 1) / m) + 1) <<< resid m st)
  else 0

/-- Trial moduli: `2`, `3`, and the `d ≤ D` with `d ≡ ±1 (mod 6)`, `d ≠ 1`. -/
def dlist (D : ℕ) : List ℕ :=
  2 :: 3 :: (List.range (D + 1)).filter fun d => d % 6 == 1 && d != 1 || d % 6 == 5

/-- Bitwise or of `f y` over `y ∈ xs`. -/
def orMap (f : ℕ → ℕ) (xs : List ℕ) : ℕ := xs.foldl (fun acc y => acc ||| f y) 0

/-- The single bit standing for `y`, if `y` lies in the window. -/
def pt (st M y : ℕ) : ℕ := if st ≤ y ∧ y < st + M then 1 <<< (y - st) else 0

/-- The candidates for `W`: `e + 2^k` with `e ∈ E`, `k < 27`. -/
def Wlist : List ℕ := E.flatMap fun e => (List.range 27).map fun k => e + 2 ^ k

def fullM (M : ℕ) : ℕ := 2 ^ M - 1
/-- Numbers divisible by `d²` for some trial modulus `d`. -/
def Qm (st M D : ℕ) : ℕ := orMap (fun d => per (d * d) st M) (dlist D)
/-- Squarefree numbers (for numbers up to `D²`). -/
def Sm (st M D : ℕ) : ℕ := fullM M ^^^ (Qm st M D &&& fullM M)
/-- Numbers `≡ 1 (mod 3)`. -/
def C1m (st M : ℕ) : ℕ := per 3 (st + 2) M &&& fullM M
/-- `L*`. -/
def Lm (st M D : ℕ) : ℕ :=
  Sm st M D &&& ((C1m st M &&& (fullM M ^^^ orMap (pt st M) Wlist)) ||| orMap (pt st M) E)
/-- Numbers with a move `x ↦ x - 2^k`, `k < 14`, into `L*`. -/
def Gm (st M D : ℕ) : ℕ := orMap (fun k => Lm st M D <<< 2 ^ k) (List.range 14)

/-- No squarefree `x ≢ 1 (mod 3)` in `[a, a + L)` lacks a move into `L*`. -/
def blockOK (a L D : ℕ) : Bool :=
  ((Sm (a - 8192) (L + 8192) D &&& (fullM (L + 8192) ^^^ C1m (a - 8192) (L + 8192)) &&&
    (fullM (L + 8192) ^^^ Gm (a - 8192) (L + 8192) D)) >>> 8192) == 0

/-! ### Bit lemmas -/

theorem testBit_orMap (f : ℕ → ℕ) (xs : List ℕ) (i : ℕ) :
    (orMap f xs).testBit i = true ↔ ∃ y ∈ xs, (f y).testBit i = true := by
  unfold orMap
  suffices h : ∀ a, (xs.foldl (fun acc y => acc ||| f y) a).testBit i = true ↔
      a.testBit i = true ∨ ∃ y ∈ xs, (f y).testBit i = true by
    rw [h]; simp
  induction xs with
  | nil => intro a; simp
  | cons x xs ih =>
    intro a
    rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

theorem testBit_one (i : ℕ) : (1 : ℕ).testBit i = true ↔ i = 0 := by
  rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]

theorem testBit_repD (m : ℕ) (hm : 0 < m) (t i : ℕ) :
    (repD m t).testBit i = true ↔ m ∣ i ∧ i < 2 ^ t * m := by
  induction t generalizing i with
  | zero =>
    rw [repD, testBit_one, pow_zero, one_mul]
    constructor
    · rintro rfl; exact ⟨dvd_zero m, hm⟩
    · rintro ⟨h1, h2⟩; exact Nat.eq_zero_of_dvd_of_lt h1 h2
  | succ t ih =>
    have hs : m ∣ 2 ^ t * m := dvd_mul_left m _
    have h2 : 2 ^ (t + 1) * m = 2 ^ t * m + 2 ^ t * m := by ring
    rw [repD, dbl, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, ih, ih, h2]
    generalize 2 ^ t * m = s at hs ⊢
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have := Nat.dvd_add h3 hs
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h3⟩
      by_cases hi : i < s
      · exact Or.inl ⟨h1, hi⟩
      · exact Or.inr ⟨by omega, Nat.dvd_sub h1 hs, by omega⟩

theorem dvd_iff_resid (m st i : ℕ) (hm : 0 < m) :
    m ∣ st + i ↔ resid m st ≤ i ∧ m ∣ i - resid m st := by
  have hst := Nat.div_add_mod st m
  have hs := Nat.mod_lt st hm
  unfold resid
  generalize st % m = s at hst hs ⊢
  generalize st / m = q at hst
  subst hst
  rcases Nat.eq_zero_or_pos s with h0 | h0
  · subst h0
    rw [Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.add_zero,
      Nat.dvd_add_right (dvd_mul_right m q)]
    simp
  · have hr : (m - s) % m = m - s := Nat.mod_eq_of_lt (by omega)
    rw [hr]
    by_cases hi : m - s ≤ i
    · have : m * q + s + i = m * (q + 1) + (i - (m - s)) := by rw [Nat.mul_succ]; omega
      rw [this, Nat.dvd_add_right (dvd_mul_right m _)]
      simp [hi]
    · have : m * q + s + i = m * q + (s + i) := by omega
      rw [this, Nat.dvd_add_right (dvd_mul_right m _)]
      simp only [hi, false_and, iff_false]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega

theorem testBit_per (m st M i : ℕ) (hm : 0 < m) (hi : i < M) :
    (per m st M).testBit i = true ↔ m ∣ st + i := by
  unfold per
  rw [dvd_iff_resid m st i hm]
  have hr : resid m st < m := Nat.mod_lt _ hm
  generalize resid m st = r at hr ⊢
  split_ifs with h1 h2
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, testBit_one]
    constructor
    · rintro ⟨h3, h4⟩; exact ⟨h3, by rw [h4]; exact dvd_zero m⟩
    · rintro ⟨h3, h4⟩; exact ⟨h3, Nat.eq_zero_of_dvd_of_lt h4 (by omega)⟩
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, testBit_repD m hm]
    have hlog := Nat.lt_log2_self (n := (M - r - 1) / m)
    rw [Nat.div_lt_iff_lt_mul hm] at hlog
    generalize 2 ^ (((M - r - 1) / m).log2 + 1) * m = T at hlog ⊢
    constructor
    · rintro ⟨h3, h4, -⟩; exact ⟨h3, h4⟩
    · rintro ⟨h3, h4⟩; exact ⟨h3, h4, by omega⟩
  · simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_and]
    intro h; omega

theorem testBit_pt (st M y i : ℕ) :
    (pt st M y).testBit i = true ↔ st ≤ y ∧ y < st + M ∧ i = y - st := by
  unfold pt
  split_ifs with h
  · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · intro h'; exact ⟨h.1, h.2, h'.symm⟩
    · rintro ⟨-, -, h'⟩; exact h'.symm
  · simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_and]
    intro h1 h2; exact absurd ⟨h1, h2⟩ h

theorem testBit_fullM (M i : ℕ) : (fullM M).testBit i = true ↔ i < M := by
  rw [fullM, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

theorem mem_dlist (D d : ℕ) (h : d ∈ dlist D) : 2 ≤ d := by
  simp only [dlist, List.mem_cons, List.mem_filter, List.mem_range, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  omega

theorem prime_mem_dlist (p D : ℕ) (hp : p.Prime) (hD : p ≤ D) : p ∈ dlist D := by
  simp only [dlist, List.mem_cons, List.mem_filter, List.mem_range, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  have h2' : p ≠ 2 → ¬ 2 ∣ p := fun h h' =>
    h ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h').symm
  have h3' : p ≠ 3 → ¬ 3 ∣ p := fun h h' =>
    h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h').symm
  have := hp.two_le
  omega

theorem testBit_Qm (st M D i : ℕ) (hi : i < M) :
    (Qm st M D).testBit i = true ↔ ∃ d ∈ dlist D, d * d ∣ st + i := by
  rw [Qm, testBit_orMap]
  constructor
  · rintro ⟨d, hd, h⟩
    have := mem_dlist D d hd
    exact ⟨d, hd, (testBit_per _ _ _ _ (by positivity) hi).1 h⟩
  · rintro ⟨d, hd, h⟩
    have := mem_dlist D d hd
    exact ⟨d, hd, (testBit_per _ _ _ _ (by positivity) hi).2 h⟩

/-- For `0 < st + i ≤ D²`, bit `i` of `Sm` says exactly that `st + i` is squarefree. -/
theorem testBit_Sm (st M D i : ℕ) (hi : i < M) (h0 : 0 < st + i) (hD : st + i ≤ D * D) :
    (Sm st M D).testBit i = true ↔ Squarefree (st + i) := by
  rw [Sm, Nat.testBit_xor, Nat.testBit_and, (testBit_fullM M i).2 hi, Bool.and_true,
    Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true, testBit_Qm st M D i hi]
  constructor
  · intro h
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hle : p * p ≤ D * D := le_trans (Nat.le_of_dvd h0 hpp) hD
    have hpD : p ≤ D := Nat.mul_self_le_mul_self_iff.1 hle
    exact h ⟨p, prime_mem_dlist p D hp hpD, hpp⟩
  · rintro hsq ⟨d, hd, hdd⟩
    have := mem_dlist D d hd
    have hu := hsq d hdd
    rw [Nat.isUnit_iff] at hu
    omega

theorem testBit_C1m (st M i : ℕ) (hi : i < M) :
    (C1m st M).testBit i = true ↔ (st + i) % 3 = 1 := by
  rw [C1m, Nat.testBit_and, (testBit_fullM M i).2 hi, Bool.and_true,
    testBit_per 3 (st + 2) M i (by norm_num) hi]
  omega

theorem testBit_Gm (st M D i : ℕ) :
    (Gm st M D).testBit i = true ↔
      ∃ k < 14, 2 ^ k ≤ i ∧ (Lm st M D).testBit (i - 2 ^ k) = true := by
  rw [Gm, testBit_orMap]
  simp only [List.mem_range, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]

theorem mem_Wlist (y : ℕ) (hy : y < 2 ^ 27) (h : W y) : y ∈ Wlist := by
  obtain ⟨e, he, k, hek⟩ := h
  have hk : k < 27 := by
    by_contra hk
    have : 2 ^ 27 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  simp only [Wlist, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨e, he, k, hk, hek⟩

/-- A set bit of `Lm`, for numbers up to `D²`, gives an element of `L*`. -/
theorem Lstar_of_testBit_Lm (st M D j : ℕ) (hj : j < M) (h0 : 0 < st + j)
    (hD : st + j ≤ D * D) (hW : st + j < 2 ^ 27) (h : (Lm st M D).testBit j = true) :
    Lstar (st + j) := by
  rw [Lm, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true,
    Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor, (testBit_fullM M j).2 hj,
    Bool.true_xor, Bool.not_eq_true', testBit_Sm st M D j hj h0 hD,
    testBit_C1m st M j hj] at h
  obtain ⟨hsq, ⟨h1, hw⟩ | he⟩ := h
  · refine ⟨hsq, Or.inl ⟨h1, fun hWy => ?_⟩⟩
    have hb : (orMap (pt st M) Wlist).testBit j = true :=
      (testBit_orMap _ _ _).2 ⟨st + j, mem_Wlist _ hW hWy, (testBit_pt _ _ _ _).2
        ⟨by omega, by omega, by omega⟩⟩
    rw [hb] at hw; exact absurd hw (by simp)
  · obtain ⟨y, hy, hb⟩ := (testBit_orMap _ _ _).1 he
    obtain ⟨hy1, -, rfl⟩ := (testBit_pt _ _ _ _).1 hb
    refine ⟨hsq, Or.inr ?_⟩
    rwa [show st + (y - st) = y by omega]

/-- **Soundness of the block check.** -/
theorem blockOK_sound (a L : ℕ) (h : blockOK a L 10000 = true) (ha : 8192 < a)
    (haL : a + L ≤ 10 ^ 8 + 1) (x : ℕ) (hax : a ≤ x) (hxL : x < a + L)
    (hsq : Squarefree x) (h3 : x % 3 ≠ 1) :
    ∃ k m, 0 < m ∧ m + 2 ^ k = x ∧ Lstar m := by
  rw [blockOK, beq_iff_eq] at h
  have hb := congrArg (fun n => n.testBit (x - a)) h
  simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at hb
  have hi : 8192 + (x - a) < L + 8192 := by omega
  have hx : a - 8192 + (8192 + (x - a)) = x := by omega
  generalize 8192 + (x - a) = i at hb hi hx
  generalize hst : a - 8192 = st at hb hx
  generalize hM : L + 8192 = M at hb hi
  subst hx
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
    (testBit_fullM M i).2 hi, Bool.true_xor, Bool.true_xor,
    (testBit_Sm st M 10000 i hi (by omega) (by omega)).2 hsq, Bool.true_and,
    Bool.and_eq_false_iff, Bool.not_eq_false', Bool.not_eq_false'] at hb
  rcases hb with hc | hg
  · exact absurd ((testBit_C1m st M i hi).1 hc) h3
  · obtain ⟨k, -, hk, hl⟩ := (testBit_Gm st M 10000 i).1 hg
    clear h hg
    have hst1 : 1 ≤ st := by omega
    have hx8 : st + i ≤ 100000000 := by omega
    have hle : st + (i - 2 ^ k) ≤ st + i := Nat.add_le_add_left (Nat.sub_le _ _) _
    have hm1 : 0 < st + (i - 2 ^ k) := Nat.lt_of_lt_of_le hst1 (Nat.le_add_right _ _)
    have hm2 : st + (i - 2 ^ k) ≤ 10000 * 10000 := le_trans hle (by norm_num; omega)
    have hm3 : st + (i - 2 ^ k) < 2 ^ 27 := lt_of_le_of_lt hle (by norm_num; omega)
    have hj : i - 2 ^ k < M := lt_of_le_of_lt (Nat.sub_le _ _) hi
    have hL := Lstar_of_testBit_Lm st M 10000 (i - 2 ^ k) hj hm1 hm2 hm3 hl
    refine ⟨k, st + (i - 2 ^ k), hm1, ?_, hL⟩
    rw [Nat.add_assoc, Nat.sub_add_cancel hk]

end Pow2Squarefree
