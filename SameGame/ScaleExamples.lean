module

public import SameGame.Construction

@[expose] public section

/-!
# Size comparisons in the manuscript

The first positive winning exponent lies between two explicit powers of
two. Compare these powers to 3^n without computing any game word. The
strict rounding intervals for the endpoint ratios are expressed by
cross multiplication, so they require no floating-point arithmetic.
-/
namespace SameGame.Sizes

/-- First positive winning exponent. -/
def First (w : List (Fin 3)) (d : ℕ) : Prop :=
  0 < d ∧ Win (power w d) ∧ ∀ i : ℕ, 0 < i → i < d → ¬Win (power w i)

theorem first_interval {m : ℕ} (hm : 2 ≤ m) :
    ∃ (w : List (Fin 3)) (d : ℕ), w.length = size m ∧ First w d ∧
      2^(M m-2-H m) < d ∧ d < 2^(M m+3) := by
  classical
  obtain ⟨w,len,yes,no⟩ := explicit_delay hm
  have ex : ∃ d : ℕ, 0 < d ∧ Win (power w d) := ⟨_, Menu.pos m hm, yes⟩
  let d := Nat.find ex
  obtain ⟨pos,h⟩ := Nat.find_spec ex
  refine ⟨w,d,len,⟨pos,h,fun i hi lt win => Nat.find_min ex lt ⟨hi,win⟩⟩,?_,?_⟩
  · by_contra! hle
    exact no d pos (hle.trans ((cutoff_bound hm).trans (Nat.le_succ _))) h
  · have up : d ≤ 7*2^(M m)-10 := Nat.find_min' ex ⟨Menu.pos m hm,yes⟩
    have : 0 < 2^(M m) := Nat.pow_pos (by decide)
    rw [Nat.pow_add]
    omega

private theorem low {u n : ℕ} (hn : 0 < n) (h : u*53 < 84*n) :
    2^u < 3^n := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 53 ≠ 0)).mp
  calc
    (2^u)^53 = 2^(u*53) := (Nat.pow_mul _ _ _).symm
    _ < 2^(84*n) := Nat.pow_lt_pow_right (by decide) h
    _ = (2^84)^n := Nat.pow_mul _ _ _
    _ < (3^53)^n := (Nat.pow_lt_pow_iff_left hn.ne').mpr (by decide)
    _ = (3^n)^53 := by rw [← Nat.pow_mul,mul_comm, Nat.pow_mul]

private theorem high {u n : ℕ} (hn : 0 < n) (h : 65*n < u*41) :
    3^n < 2^u := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 41 ≠ 0)).mp
  calc
    (3^n)^41 = (3^41)^n := by rw [← Nat.pow_mul,mul_comm, Nat.pow_mul]
    _ < (2^65)^n := (Nat.pow_lt_pow_iff_left hn.ne').mpr (by decide)
    _ = 2^(65*n) := (Nat.pow_mul _ _ _).symm
    _ < 2^(u*41) := Nat.pow_lt_pow_right (by decide) h
    _ = (2^u)^41 := Nat.pow_mul _ _ _

private theorem clog {u j : ℕ} (h : 2^j < u) (e : u ≤ 2^(j+1)) :
    Nat.clog 2 u = j+1 := by
  have hle := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr e
  have nle : ¬ Nat.clog 2 u ≤ j :=
    fun a => (Nat.not_le_of_lt h) ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp a)
  omega

theorem small_example :
    N 2 = 2743162 ∧ size 2 = 2252618099005690 ∧ M 2 - 2 - H 2 = 18 := by
  have h : H 2 = 10 := clog (j := 9) (by decide) (by decide)
  have t' : t 2 = 19 := clog (j := 18) (by decide) (by decide)
  unfold size ell K f
  rw [h,t']
  decide

private def formula (m h u : ℕ) : ℕ :=
  N m * (2 * (9 * (444716 + 3050 * h) + 13) * (2 * (10 + 2 * u)) + 1)

private theorem compute {m h u : ℕ} (P : ℕ → ℕ → Prop) (hh : H m = h) (ht : t m = u)
    (test : P h (formula m h u)) : P (H m) (size m) := by
  subst h u
  exact test

theorem large_example :
    2 * size (10^24) < M (10^24) - 2 - H (10^24) :=
  compute (m := 10^24) (h := 167) (u := 175) (fun h n => 2*n < M (10^24) - 2 - h)
    (clog (j := 166) (by decide) (by decide))
    (clog (j := 174) (by decide) (by decide)) (by decide)

/-- Both ratios lie strictly within half a unit of the last displayed
decimal of v/10^6 and the interval width is less than 7/10^45. -/
def Rounded (m v h n : ℕ) : Prop :=
  (2*v-1)*n < 2000000*(M m-2-h) ∧
  2000000*(M m+3) < (2*v+1)*n ∧
  10^45*(M m+3 - (M m-2-h)) < 7*n

theorem low_scale :
    Rounded 2390000000000000 1584640 (H 2390000000000000) (size 2390000000000000) ∧
      (M 2390000000000000+3)*53 < 84*size 2390000000000000 :=
  compute (m := 2390000000000000) (h := 110) (u := 118)
    (fun h n => Rounded 2390000000000000 1584640 h n ∧ (M 2390000000000000+3)*53 < 84*n)
    (clog (j := 109) (by decide) (by decide))
    (clog (j := 117) (by decide) (by decide)) (by unfold Rounded; decide)

theorem high_scale :
    Rounded 2395000000000000 1587955 (H 2395000000000000) (size 2395000000000000) ∧
      65*size 2395000000000000 < (M 2395000000000000-2-H 2395000000000000)*41 :=
  compute (m := 2395000000000000) (h := 110) (u := 118)
    (fun h n => Rounded 2395000000000000 1587955 h n ∧ 65*n < (M 2395000000000000-2-h)*41)
    (clog (j := 109) (by decide) (by decide))
    (clog (j := 117) (by decide) (by decide)) (by unfold Rounded; decide)

private theorem earlier {m : ℕ} (hm : 2 ≤ m) (h : (M m+3)*53 < 84*size m) :
    ∃ (w : List (Fin 3)) (d : ℕ), w.length = size m ∧ First w d ∧ d < 3^w.length := by
  obtain ⟨w,d,len,f,_,hi⟩ := first_interval hm
  refine ⟨w,d,len,f,?_⟩
  rw [len]
  exact hi.trans (low (size_pos _) h)

private theorem later {m : ℕ} (hm : 2 ≤ m) (h : 65*size m < (M m-2-H m)*41) :
    ∃ (w : List (Fin 3)) (d : ℕ), w.length = size m ∧ First w d ∧ 3^w.length < d := by
  obtain ⟨w,d,len,f,lo,_⟩ := first_interval hm
  refine ⟨w,d,len,f,?_⟩
  rw [len]
  exact (high (size_pos _) h).trans lo

theorem below :
    ∃ (w : List (Fin 3)) (d : ℕ),
      w.length = size 2390000000000000 ∧ First w d ∧ d < 3^w.length :=
  earlier (m := 2390000000000000) (by decide) low_scale.2

theorem above :
    ∃ (w : List (Fin 3)) (d : ℕ),
      w.length = size 2395000000000000 ∧ First w d ∧ 3^w.length < d :=
  later (m := 2395000000000000) (by decide) high_scale.2

end SameGame.Sizes
