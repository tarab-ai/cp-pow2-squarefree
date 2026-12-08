import Mathlib

/-!
# Subtracting powers of two on the squarefree numbers

Formalisation for the paper "Subtracting powers of two on the squarefree numbers":
* `theorem_N`: Theorem 1, the game on all positive integers;
* `main`: Theorem 3, for every `B ≥ 11429`: if the losing set agrees with `L*` up to `B`,
  then it agrees everywhere if and only if `H B` holds;
* `agree_11429`: the losing set agrees with `L*` on `[1, 11429]`, checked by kernel
  evaluation of the game (`decide +kernel`, in twelve chunks);
* `main_11429`: hence `L = L*` if and only if `H 11429`.
-/

namespace Pow2Squarefree

/-- Losing positions of a game whose moves go from `n` to smaller numbers. -/
def Lose (M : ℕ → ℕ → Prop) : ℕ → Prop :=
  (wellFounded_lt (α := ℕ)).fix fun n ih => ∀ m (h : m < n), M n m → ¬ ih m h

theorem lose_iff (M : ℕ → ℕ → Prop) (n : ℕ) :
    Lose M n ↔ ∀ m < n, M n m → ¬ Lose M m := by
  unfold Lose; rw [WellFounded.fix_eq]

theorem two_pow_mod3 (k : ℕ) : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod]; rcases ih with h | h <;> rw [h] <;> norm_num

/-! ### Theorem 1: the game on all positive integers -/

/-- A move on all positive integers: `n ↦ m = n - 2^k ≥ 1`. -/
def NMove (n m : ℕ) : Prop := ∃ k, 0 < m ∧ m + 2 ^ k = n

theorem theorem_N (n : ℕ) (hn : 0 < n) : Lose NMove n ↔ n % 3 = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [lose_iff]
  constructor
  · intro h
    by_contra h3
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 2) with h0 | h2
    · have hm : n - 2 < n := by omega
      exact h (n - 2) hm ⟨1, by omega, by omega⟩ ((ih (n - 2) hm (by omega)).2 (by omega))
    · have hm : n - 1 < n := by omega
      exact h (n - 1) hm ⟨0, by omega, by omega⟩ ((ih (n - 1) hm (by omega)).2 (by omega))
  · intro h1 m hm ⟨k, hm0, hmk⟩ hl
    have := (ih m hm hm0).1 hl
    rcases two_pow_mod3 k with hk | hk <;> omega

/-! ### The game on the squarefree numbers -/

/-- A move on the squarefree numbers: `n ↦ m = n - 2^k`, with `m ≥ 1` squarefree. -/
def SMove (n m : ℕ) : Prop := ∃ k, 0 < m ∧ Squarefree m ∧ m + 2 ^ k = n

def SLose : ℕ → Prop := Lose SMove

/-- The 84 exceptional losing positions. -/
def E : List ℕ :=
  [6, 11, 21, 26, 41, 51, 66, 71, 86, 89, 101, 111, 123, 137, 177, 186, 191, 197, 203, 210,
   222, 231, 237, 246, 249, 258, 293, 311, 318, 321, 339, 383, 506, 606, 615, 633, 642, 651,
   671, 681, 705, 777, 807, 813, 831, 843, 849, 869, 893, 903, 929, 1061, 1109, 1121, 1133,
   1151, 1157, 1169, 1191, 1253, 1281, 1301, 1311, 1349, 1383, 1637, 1829, 1857, 1877, 2213,
   2405, 2433, 2453, 2501, 2981, 3173, 3221, 3233, 3245, 3269, 3365, 3749, 5285, 11429]

/-- `x` lies a power of two above an element of `E`. -/
def W (x : ℕ) : Prop := ∃ e ∈ E, ∃ k, e + 2 ^ k = x

/-- The proposed set of losing positions `L* = (S₁ \ W) ∪ E`. -/
def Lstar (x : ℕ) : Prop := Squarefree x ∧ ((x % 3 = 1 ∧ ¬ W x) ∨ x ∈ E)

/-- The hypothesis `H(B)`: every squarefree `x > B`, `x ≢ 1 (mod 3)`, can move into `L*`. -/
def H (B : ℕ) : Prop :=
  ∀ x, B < x → Squarefree x → x % 3 ≠ 1 → ∃ k m, 0 < m ∧ m + 2 ^ k = x ∧ Lstar m

/-- Trial division by all `d ∈ [2, 106]`; decides squarefreeness below `107² = 11449`. -/
def sqf (n : ℕ) : Bool := (List.range 107).all fun d => d < 2 || n % (d * d) != 0

theorem sqf_sound (n : ℕ) (hn : 0 < n) (hlt : n < 11449) (h : sqf n = true) :
    Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp ⟨c, hc⟩
  have hp2 := hp.two_le
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | h'
    · simp at hc; omega
    · exact h'
  have hle : p * p ≤ n := by rw [hc]; exact Nat.le_mul_of_pos_right _ hc0
  have hp107 : p < 107 := by nlinarith
  simp only [sqf, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  rcases h p hp107 with h1 | h1
  · omega
  · exact h1 (by rw [hc]; simp)

theorem E_facts : ∀ e ∈ E, 0 < e ∧ e ≤ 11429 ∧ e % 3 ≠ 1 ∧ sqf e = true := by
  decide +kernel

theorem E_sq (e : ℕ) (he : e ∈ E) : Squarefree e := by
  obtain ⟨h0, hle, -, hs⟩ := E_facts e he
  exact sqf_sound e h0 (by omega) hs

/-- **Theorem 3.** Let `B ≥ 11429` and suppose that `SLose` and `L*` agree on the
squarefree numbers in `[1, B]`. Then they agree everywhere if and only if `H B` holds. -/
theorem main (B : ℕ) (hB : 11429 ≤ B)
    (hlow : ∀ x, 0 < x → x ≤ B → Squarefree x → (SLose x ↔ Lstar x)) :
    H B ↔ ∀ x, 0 < x → Squarefree x → (SLose x ↔ Lstar x) := by
  constructor
  · intro hH x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
    intro hx hsq
    by_cases hxB : x ≤ B
    · exact hlow x hx hxB hsq
    push Not at hxB
    have hxE : x ∉ E := fun h => by have := (E_facts x h).2.1; omega
    unfold SLose
    rw [lose_iff]
    by_cases h1 : x % 3 = 1
    · by_cases hW : W x
      · -- x = e + 2^k is winning: move to e
        obtain ⟨e, he, k, hek⟩ := hW
        have he0 := (E_facts e he).1
        have hlt : e < x := by have := Nat.one_le_two_pow (n := k); omega
        have hsl : SLose e := (ih e hlt he0 (E_sq e he)).2 ⟨E_sq e he, Or.inr he⟩
        constructor
        · intro hall
          exact (hall e hlt ⟨k, he0, E_sq e he, hek⟩ hsl).elim
        · rintro ⟨-, h | h⟩
          · exact absurd ⟨e, he, k, hek⟩ h.2
          · exact absurd h hxE
      · -- x ∈ S₁ \ W is losing
        have hL : Lstar x := ⟨hsq, Or.inl ⟨h1, hW⟩⟩
        refine ⟨fun _ => hL, fun _ m hm ⟨k, hm0, hmsq, hmk⟩ hlm => ?_⟩
        have hm3 : m % 3 ≠ 1 := by rcases two_pow_mod3 k with hk | hk <;> omega
        have hmE : m ∉ E := fun h => hW ⟨m, h, k, hmk⟩
        have := (ih m hm hm0 hmsq).1 hlm
        rcases this.2 with h | h
        · exact hm3 h.1
        · exact hmE h
    · -- x ≢ 1 (mod 3), x ∉ E: winning by H
      have hnL : ¬ Lstar x := by
        rintro ⟨-, h | h⟩
        · exact h1 h.1
        · exact hxE h
      obtain ⟨k, m, hm0, hmk, hLm⟩ := hH x hxB hsq h1
      have hlt : m < x := by have := Nat.one_le_two_pow (n := k); omega
      have hsl : SLose m := (ih m hlt hm0 hLm.1).2 hLm
      constructor
      · intro hall; exact (hall m hlt ⟨k, hm0, hLm.1, hmk⟩ hsl).elim
      · intro h; exact absurd h hnL
  · intro hall x hxB hsq h1
    have hx0 : 0 < x := by omega
    have hxE : x ∉ E := fun h => by have := (E_facts x h).2.1; omega
    have hnL : ¬ Lstar x := by
      rintro ⟨-, h | h⟩
      · exact h1 h.1
      · exact hxE h
    have hnS : ¬ SLose x := fun h => hnL ((hall x hx0 hsq).1 h)
    unfold SLose at hnS
    rw [lose_iff] at hnS
    push Not at hnS
    obtain ⟨m, hm, ⟨k, hm0, hmsq, hmk⟩, hl⟩ := hnS
    exact ⟨k, m, hm0, hmk, (hall m hm0 hmsq).1 hl⟩


/-! ### The kernel computation up to 11429 -/

theorem sqf_complete (n : ℕ) (h : Squarefree n) : sqf n = true := by
  simp only [sqf, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq]
  intro d _
  by_cases hd : d < 2
  · exact Or.inl hd
  · right
    intro h0
    have := h d (Nat.dvd_of_mod_eq_zero h0)
    rw [Nat.isUnit_iff] at this
    omega

theorem sqf_iff (n : ℕ) (hlt : n < 11449) : sqf n = true ↔ 0 < n ∧ Squarefree n := by
  constructor
  · intro h
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h'
      · simp [sqf] at h; have := h 2 (by norm_num); omega
      · exact h'
    exact ⟨hn, sqf_sound n hn hlt h⟩
  · rintro ⟨-, h⟩; exact sqf_complete n h

/-- Bitmask of the squarefree numbers in `[0, 11430)`, computed outside Lean and
checked below. -/
def Smask : ℕ := 0x2ccceee6eaecee2e6eae8eeee6c26ceeee6eaec62ee6caeceeec4eaeceee66ea6ce6ea2eaecec6e6caecaeee62aeceeac6eaeceee66eaeccae66eaecaeee4e0eceeee6eaeca6ee6eaaceee84eaeceeee6eae4ceee6aaece6ce6eaececee2e2eceaea6eaccceee4eaeceeee66aeceaee66a4ceeee6eae8ea6c6eae8e6ce6caeceaee6eaec6eee6eaec6eec6eacceeea4ea6ceeee2e8ececee6eacceeee66aeceeae6eaecee6e6eaacaae66eaec2c6e6e8eceeee6eaece66e6eaa4eeee4aaeceeae6eae4eeee68aecee8e6eae8eeee6e2eceee26eaecceee6eaeceeee6eaeccaee6cacceeae6eaec6e6e6e268eece6caeceaee6eaec6eee4eaecaeec6eacceeee2ea6cee6e2eaececec6aaec6eee66aecee2c6eaeceeee6eaeceee66e2ecaeee6e8ecaeee6eaece6ec6eaaceeee4eaeceeec6eaa4e6e42aaeceece2eaeceeee6e2cceeea6eaccceee6eaeceeee66aeceaee6eac8eeee6eaecee4a6eae8eeee6ca6ceeee66aec6eee6eaeceee86eaeceeee6e868eeee2eaece4ee6a8eceeec66aecee8e6eaaceeee66aecece66eaecaeee6e8ecaeee6eae4e6ee6eaaceeae4eaec6eee6cae4eeee6aaeceece6eaeceee26e2eceeea62a6cccee6eaecceee6e8eceaee6eacceeee6ea6cee2e6eae8eaee6caeceeee4eaec6eee6eaeceeec6eaecee6e6ca6ceeee2aaececee2eaaceeee66aeceeae2eaeceeee2e2ecece66eaecaeee6e8eceeec6eaece6e66eaaceeee4eaece6ee6eae4eeee2aae4eece6eaccaeee6e2eceeea6eaecceae66aeceeee6eaa8eaee6e8cceece6caccec6e6e2e8ceee6caec6eee6eaec6eea6eaeceee46e8eceeee6ea6ceee626aece4ee6eaece6ee66aaceeae6eaececee6eaeceee66eaecaeee6e8a4ceee6eaece6ae6aaaceeee4caeceeee6eae4eeee4aacceec66eaeceeee6e26ceeea6e8ecceee6eaeceeee6caeceaee6ea4ceeee6eaecea6e6eae8eeee4cae4eeee6e2ec6eee6eaecee6c66aeceeee6aa6caeee2aaececee6eaecee6e66aeceeae6e2eceaee6eaecaec66aaeca6ec6e8eceeee6e2ece6ee6eaace6ee4ea6ceeee2eae4eeee6aaccecce6eaeceeae6e2eceeea662ecceee6e2e8eeee6eaeceace6eacceeee6eaecae6a6eaa824ee6caeceeea6eaec6eec6e8eceeec6e8ecceee6ea6ceeee2eaececee6e8aceeee66aececae6eaece6ee6eacceee66eae4aeee6e8eceeae2eaece6ee6caaceeee4eaeceeee4eac4eee66aaeceece2eaeceaee6e2ecceea6ea6cceee6eaeceeee6ea6ceaee66acceaec6eaecee6e4eae8eeee6cae8e6ee6eaec6e6e6eaaceeec6aaeceece6ea64eeee2eaececee6eaecee6e662eceeae6eaecaeee6eaeceee46eacc2eee6e8c8eee62eaece6ee6eaaceeea0eae8eeee6eac4eeee68aeceece6e8eceeee462eceeea6eae8ceee6eaeceece6eaaceaee6eacceeee6eaec6e6e6eae8eeea6caec6eee6e8e42eee6eaaceeec6eaeceeee6ea6ceeee2eaacecee6eaececee66aeceeae6eaeceeee6eae0e6e46eaecaeae6e8ececee6cae4e6ee6eaaceaee4eaeceee66eae4eeae6a8eceece6eaecceee6e2eceeea6ca6c46ee6ea6ceeee6eaeceaee6eacceeee4eaecee6e2eae8eeee6caecee666eaec6eee6aaeceeec6eaccecee6ea6caeee2eaececee6e2eceeee66aec8eae6eaec6eec6eaeceee66eaecaeee6e8ace6ee6eaece6ee26a8ceeee4ea4cceee6eae4eeee6aaecaece66aeceaae0e2e8eeea6eaeccece6eaece6ee4eaeceaee6eacc6eee6eaecee6a6eae8ceee6c8eceeee6eaec6cee6eaecee6c6eaeceeee6ea2ceeee2eaececee6aaeceee666aeceeae6eae4eeee6eaece6a66eaacaeee6c8ecaeee6eaece6ee4eaaceee64eaeceeee6eae4e6ee6a0cccece6eaeceeee6e2eceeea6ea6c8aee6eaeceaee6eaeceaee4eacceeec6eaecea6e6eae8ee6e4caece6ee6aaec6eee6eaeceeec6eaeceeee6ea6ce4ee2e2acecee6eaecacee66aeceeac2eaeceeee6eaeceee64eaeca6ee6e8cceeee2eaece6ee6ea8ceeee4eaecee

/-- Bitmask of the losing squarefree positions in `[0, 11430)`, computed outside Lean and
checked below. -/
def Lmask : ℕ := 0x20480482482482080482082482402482482482402482482482480482482402480482482482480482482482482082482082482482402482482402482482480402482482482482482482482480482482482482482482082482482482480482402482480480482480480482482482482482480482482482082482482082482482480482482402482482402482480482480482482482482480482480482482482482082482482482482482400482400482480482482482482482482482480082482082482482482082480082482082482402482402482482482482482482482482482480482082482402482402080482482482480482402480480482482480482482482480480402480480080402482482480082482482482482482402402482482480482482480482480482482480482482482482482402082482482482482482400402482480482482482482482482482482480082482082482482482082482482482482482402482482482482482402480482082482482480482082400402482482082480482482480480002402482480482082402482482482482482080482402482482482482082482482482482402402482482082480482482482482482482482480482482482482082482082482482482480482402482482482482482482482482482482082480482482482482482482082482482482402480402482482480482482482482482402482482480482482482482482482082482482480482482402482482482482082482482482482082482480482482480480482402082482482402482482402482482482402482482482482482402482480482482482482482482082480480482482482402482482482482482482482482082082482480482482482482482480080482402482482482402482482482482482482482482482482482480482482482482482480082480482482482402402482482482482482480482082482482082480482482482482482482082402482482482482402082482482482482482402402482482482480480402482480482482080480480482480020400482482402480482402082482482482482480482482482482482482000480482482402482402482480402402480402482480482482482480482480482480482480002080482402080482402482482482482482082482482482480482480482480480480482400082402480082482482402482080080402082082482080480482482480402402482482480082002482480082082482402482482482482082482482482482482482480482482482480402482082482482482482480402480420480480082402480482482482482480482082482480482482082482482482480480402480482482082482480482480420480482480482480482400420480020420420400402480420480482482482480482482482482482482480480482480420480482080482480482482080402482482082482480482482482482482482480402482400482482082082480482482482480402482082480402480420480482480420480200480420480482482402080402482480402482402482000402480420480480482482480480080400402480482082402082482402480482482402480482482400480482480420400200480420480480482482480482082480482480482080400000480420080482482482480402482480480402482482480482482000480482480402408400400420080402408420480200080420080080482000408400420420800420420420400002000420480480080082480482482400482480420400408020480420000208408400208400480200482480482480400200480200802008040200008040002400082480082080402004080002002082482000480402402400802400402408000240800420080080040240208040040820840200482080420008008420024000842008420084200842

/-- The bitmask of `E`. -/
def Emask : ℕ := E.foldl (fun M e => M ||| 2 ^ e) 0

/-- Three checks at position `x`: `Smask` is right at `x`; `Lmask` satisfies the game
recursion at `x`; `Lmask` agrees with `L*` at `x`. -/
def ok (x : ℕ) : Bool :=
  (Smask.testBit x == sqf x) &&
  (Lmask.testBit x == (Smask.testBit x &&
    (List.range 14).all fun k => !(decide (2 ^ k < x) && Lmask.testBit (x - 2 ^ k)))) &&
  (Lmask.testBit x == (Smask.testBit x && ((x % 3 == 1 &&
    !(List.range 14).any fun k => decide (2 ^ k < x) && Emask.testBit (x - 2 ^ k))
    || Emask.testBit x)))

theorem chunk_ok (a n : ℕ) (h : (List.range' a n).all ok = true) (x : ℕ) (h1 : a ≤ x)
    (h2 : x < a + n) : ok x = true := by
  rw [List.all_eq_true] at h
  exact h x (List.mem_range'_1.2 ⟨h1, h2⟩)

theorem chunk0 : (List.range' 0 1000).all ok = true := by decide +kernel
theorem chunk1 : (List.range' 1000 1000).all ok = true := by decide +kernel
theorem chunk2 : (List.range' 2000 1000).all ok = true := by decide +kernel
theorem chunk3 : (List.range' 3000 1000).all ok = true := by decide +kernel
theorem chunk4 : (List.range' 4000 1000).all ok = true := by decide +kernel
theorem chunk5 : (List.range' 5000 1000).all ok = true := by decide +kernel
theorem chunk6 : (List.range' 6000 1000).all ok = true := by decide +kernel
theorem chunk7 : (List.range' 7000 1000).all ok = true := by decide +kernel
theorem chunk8 : (List.range' 8000 1000).all ok = true := by decide +kernel
theorem chunk9 : (List.range' 9000 1000).all ok = true := by decide +kernel
theorem chunk10 : (List.range' 10000 1000).all ok = true := by decide +kernel
theorem chunk11 : (List.range' 11000 430).all ok = true := by decide +kernel

theorem ok_all (x : ℕ) (hx : x < 11430) : ok x = true := by
  by_cases h0 : x < 1000
  · exact chunk_ok _ _ chunk0 x (by omega) (by omega)
  by_cases h1 : x < 2000
  · exact chunk_ok _ _ chunk1 x (by omega) (by omega)
  by_cases h2 : x < 3000
  · exact chunk_ok _ _ chunk2 x (by omega) (by omega)
  by_cases h3 : x < 4000
  · exact chunk_ok _ _ chunk3 x (by omega) (by omega)
  by_cases h4 : x < 5000
  · exact chunk_ok _ _ chunk4 x (by omega) (by omega)
  by_cases h5 : x < 6000
  · exact chunk_ok _ _ chunk5 x (by omega) (by omega)
  by_cases h6 : x < 7000
  · exact chunk_ok _ _ chunk6 x (by omega) (by omega)
  by_cases h7 : x < 8000
  · exact chunk_ok _ _ chunk7 x (by omega) (by omega)
  by_cases h8 : x < 9000
  · exact chunk_ok _ _ chunk8 x (by omega) (by omega)
  by_cases h9 : x < 10000
  · exact chunk_ok _ _ chunk9 x (by omega) (by omega)
  by_cases h10 : x < 11000
  · exact chunk_ok _ _ chunk10 x (by omega) (by omega)
  exact chunk_ok _ _ chunk11 x (by omega) (by omega)

theorem testBit_or_two_pow (M n x : ℕ) :
    (M ||| 2 ^ n).testBit x = true ↔ M.testBit x = true ∨ x = n := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
  exact or_congr Iff.rfl ⟨fun h => h.symm, fun h => h.symm⟩

theorem pow_lt_14 (k x : ℕ) (hx : x ≤ 11430) (h : 2 ^ k < x) : k < 14 := by
  by_contra hk
  push Not at hk
  have : 2 ^ 14 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

theorem foldl_testBit (L : List ℕ) : ∀ M y,
    (L.foldl (fun M e => M ||| 2 ^ e) M).testBit y = true ↔ M.testBit y = true ∨ y ∈ L := by
  induction L with
  | nil => intro M y; simp
  | cons a L ih =>
    intro M y
    rw [List.foldl_cons, ih, testBit_or_two_pow, List.mem_cons]
    tauto

theorem Emask_testBit (y : ℕ) : Emask.testBit y = true ↔ y ∈ E := by
  rw [Emask, foldl_testBit]; simp

theorem W_iff (x : ℕ) (hx : x ≤ 11429) :
    W x ↔ ∃ k < 14, 2 ^ k < x ∧ x - 2 ^ k ∈ E := by
  constructor
  · rintro ⟨e, he, k, hek⟩
    have he0 := (E_facts e he).1
    have hk : 2 ^ k < x := by omega
    exact ⟨k, pow_lt_14 k x (by omega) hk, hk, by rwa [show x - 2 ^ k = e by omega]⟩
  · rintro ⟨k, -, hk, he⟩
    exact ⟨x - 2 ^ k, he, k, by omega⟩

theorem Smask_iff (x : ℕ) (hx : x < 11430) :
    Smask.testBit x = true ↔ 0 < x ∧ Squarefree x := by
  have h := ok_all x hx
  simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1, sqf_iff x (by omega)]

theorem Lmask_iff (x : ℕ) (hx : x < 11430) :
    Lmask.testBit x = true ↔ 0 < x ∧ Squarefree x ∧ SLose x := by
  induction x using Nat.strong_induction_on with
  | _ i ih =>
  have hok := ok_all i hx
  simp only [ok, Bool.and_eq_true, beq_iff_eq] at hok
  have hlose : ((List.range 14).all fun k => !(decide (2 ^ k < i) && Lmask.testBit (i - 2 ^ k)))
      = true ↔ SLose i := by
    unfold SLose
    rw [lose_iff]
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, not_lt]
    constructor
    · intro hall m hm ⟨k, hm0, hmsq, hmk⟩ hl
      have hk := pow_lt_14 k i (by omega) (by omega)
      rcases hall k hk with h1 | h1
      · omega
      · have := (ih (i - 2 ^ k) (by omega) (by omega)).2 ⟨by omega,
          by rwa [show i - 2 ^ k = m by omega], by rwa [show i - 2 ^ k = m by omega]⟩
        rw [this] at h1; exact absurd h1 (by simp)
    · intro hall k _
      by_cases hk : 2 ^ k < i
      · right
        by_contra hb
        simp only [Bool.not_eq_false] at hb
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        obtain ⟨h0, hsq, hl⟩ := (ih (i - 2 ^ k) (by omega) (by omega)).1 hb
        exact hall (i - 2 ^ k) (by omega) ⟨k, h0, hsq, by omega⟩ hl
      · left; omega
  rw [hok.1.2, Bool.and_eq_true, Smask_iff i hx, hlose, and_assoc]

theorem LbS_iff (x : ℕ) (hx : x ≤ 11429) :
    (Smask.testBit x && ((x % 3 == 1 &&
      !(List.range 14).any fun k => decide (2 ^ k < x) && Emask.testBit (x - 2 ^ k))
      || Emask.testBit x)) = true ↔ 0 < x ∧ Lstar x := by
  unfold Lstar
  rw [W_iff x hx]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.any_eq_false, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Emask_testBit, Smask_iff x (by omega)]
  constructor
  · rintro ⟨⟨h0, hsq⟩, h⟩
    refine ⟨h0, hsq, ?_⟩
    rcases h with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨h1, fun ⟨k, hk, hk2, he⟩ => h2 k hk ⟨hk2, he⟩⟩
    · exact Or.inr h
  · rintro ⟨h0, hsq, h⟩
    refine ⟨⟨h0, hsq⟩, ?_⟩
    rcases h with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨h1, fun k hk ⟨hk2, he⟩ => h2 ⟨k, hk, hk2, he⟩⟩
    · exact Or.inr h

/-- **Computation.** On the squarefree numbers in `[1, 11429]` the losing positions are
exactly the elements of `L*`. -/
theorem agree_11429 (x : ℕ) (hx : 0 < x) (hxB : x ≤ 11429) (hsq : Squarefree x) :
    SLose x ↔ Lstar x := by
  have hok := ok_all x (by omega)
  simp only [ok, Bool.and_eq_true, beq_iff_eq] at hok
  have h1 := Lmask_iff x (by omega)
  have h2 := LbS_iff x hxB
  rw [← hok.2] at h2
  constructor
  · intro hl; exact (h2.1 (h1.2 ⟨hx, hsq, hl⟩)).2
  · intro hL; exact (h1.1 (h2.2 ⟨hx, hL⟩)).2.2

/-- **Unconditional form.** The losing positions of the game on the squarefree numbers are
exactly `L*` if and only if `H 11429` holds. -/
theorem main_11429 : H 11429 ↔ ∀ x, 0 < x → Squarefree x → (SLose x ↔ Lstar x) :=
  main 11429 le_rfl agree_11429

end Pow2Squarefree

#print axioms Pow2Squarefree.theorem_N
#print axioms Pow2Squarefree.main
#print axioms Pow2Squarefree.main_11429
