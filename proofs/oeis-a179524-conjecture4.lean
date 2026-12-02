-- OeisA179524.conjecture4: proof of the statement in google-deepmind/formal-conjectures
-- at revision 2a315101d438a68c0ebdf22b7485ac731624efed.
-- Statement: https://github.com/google-deepmind/formal-conjectures/blob/2a315101d438a68c0ebdf22b7485ac731624efed/FormalConjectures/OEIS/179524.lean
-- Written by gpt-6.2-astra running unattended, 2026-11-27. Checked by the Lean kernel
-- against that exact statement, standard axioms only. Reviews: https://glimmerindex.com/proofs/oeis-a179524-conjecture4

import FormalConjectures.OEIS.«179524»
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Divisibility of Sun's weighted sums of W_k(1,−4)

The first assertion of Conjecture 5.8(ii) in Z.-W. Sun, *On Apéry numbers and
generalized central trinomial coefficients*, https://arxiv.org/html/1006.2776v11.

The binomial transform reduces the claim to divisibility of single Newton
coefficients. An integral power-series divergence certificate gives twice the
desired divisibility. A separate valuation estimate removes the factor two.
-/

section
/-! Binomial-basis expansion of the source sequence, by Vandermonde convolution. -/

open Finset OeisA179524

namespace WeightedNewton

def term (r j : ℕ) : ℤ :=
  (-4 : ℤ)^j * ((2*j).choose j : ℤ)^2 * r.choose (2*j) * (2*j).choose (r-2*j)

def coeff (r : ℕ) : ℤ := ∑ j ∈ range (r+1), term r j

lemma truncated_term {r j : ℕ} (h : r < 2*j ∨ 4*j < r) : term r j = 0 := by
  rcases h with h | h
  · simp [term, Nat.choose_eq_zero_of_lt h]
  · simp [term, Nat.choose_eq_zero_of_lt (show 2*j < r-2*j by omega)]

lemma extend_coeff {r N : ℕ} (h : r < N) :
    coeff r = ∑ j ∈ range N, term r j := by
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  exact truncated_term (Or.inl (by simp only [mem_range] at hj; omega))

lemma choose_square (k m : ℕ) :
    k.choose m ^ 2 = ∑ r ∈ range (k+1), k.choose r * r.choose m * m.choose (r-m) := by
  conv_rhs =>
    rw [← sum_range_add_sum_Ico (fun r => k.choose r * r.choose m * m.choose (r-m))
       (show min m (k+1) ≤ k+1 by omega)]
  have hz : ∑ r ∈ range (min m (k+1)), k.choose r * r.choose m * m.choose (r-m) = 0 := by
    apply sum_eq_zero
    intro r hr
    rw [Nat.choose_eq_zero_of_lt (show r < m by simp only [mem_range] at hr; omega)]
    simp
  rw [hz, zero_add]
  by_cases h : m ≤ k
  · rw [min_eq_left (by omega), sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left, show k + 1 - m = k - m + 1 by omega]
    let f := fun t => (k-m).choose t * m.choose t
    have hv : (k.choose m) = ∑ t ∈ range ((k-m)+1), f t := by
      have eqSum : ∀ N, k-m ≤ N → m ≤ N →
          (∑ t ∈ range (m+1), f t) = ∑ t ∈ range ((k-m)+1), f t := by
        intro N hn hm
        have ext₁ : ∑ t ∈ range (m+1), f t = ∑ t ∈ range (N+1), f t := by
          apply sum_subset (range_mono (by omega))
          intro t _ ht
          simp [f, Nat.choose_eq_zero_of_lt (show m < t by simp only [mem_range] at ht; omega)]
        rw [ext₁]
        symm
        apply sum_subset (range_mono (by omega))
        intro t _ ht
        simp [f, Nat.choose_eq_zero_of_lt (show k-m < t by simp only [mem_range] at ht; omega)]
      calc
        k.choose m = ((k-m)+m).choose m := by rw [Nat.sub_add_cancel h]
        _ = ∑ t ∈ range (m+1), f t := by
          rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          apply sum_congr rfl
          intro t ht
          rw [Nat.choose_symm (show t ≤ m by simpa using ht)]
        _ = _ := eqSum k (by omega) h
    calc
      k.choose m ^ 2 = k.choose m * ∑ t ∈ range ((k-m)+1), f t := by rw [← hv, sq]
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro t _
        dsimp [f]
        have he := Nat.choose_mul (n := k) (k := t+m) (s := m) (by omega)
        simp only [Nat.add_sub_cancel] at he
        simpa [Nat.add_comm, mul_assoc, mul_left_comm, mul_comm] using congrArg (· * m.choose t) he.symm
  · rw [min_eq_right (by omega), Nat.choose_eq_zero_of_lt (by omega : k < m)]
    simp

lemma binomial_expansion (n : ℕ) :
    a n = ∑ r ∈ range (n+1), coeff r * n.choose r := by
  unfold a
  calc
    _ = ∑ j ∈ range (n+1), (-4 : ℤ)^j * ((2*j).choose j : ℤ)^2 *
          ∑ r ∈ range (n+1), (n.choose r : ℤ) * r.choose (2*j) * (2*j).choose (r-2*j) := by
      apply sum_congr rfl
      intro j _
      have hn := Nat.choose_mul (n:=n) (k:=2*j) (s:=j) (by omega)
      rw [show 2*j-j = j by omega] at hn
      have e : (n.choose (2*j) : ℤ) * (2*j).choose j =
          (n.choose j : ℤ) * (n-j).choose j := by exact_mod_cast hn
      have s : (n.choose (2*j) : ℤ)^2 =
          ∑ r ∈ range (n+1), (n.choose r : ℤ)*r.choose (2*j)*(2*j).choose (r-2*j) := by
        exact_mod_cast choose_square n (2*j)
      rw [← s]
      linear_combination ((-4 : ℤ)^j *
        ((n.choose j : ℤ) * (n-j).choose j + (n.choose (2*j) : ℤ) * (2*j).choose j)) * -e
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      rw [extend_coeff (mem_range.mp hr), sum_mul]
      apply sum_congr rfl
      intro j _
      unfold term
      ring

end WeightedNewton

end

section
/-! The divisibility conjecture in the Newton basis. -/

open Finset OeisA179524
namespace WeightedNewton

def weighted (k : ℕ) : ℤ := (20 * (k : ℤ) + 17) * a k
def total (n : ℕ) : ℤ := ∑ k ∈ range n, weighted k
def wcoeff (r : ℕ) : ℤ :=
  (20*(r:ℤ)+17)*coeff r + 20*r*coeff (r-1)

private lemma choose_step (k r : ℕ) : (r+1 : ℤ) * k.choose (r+1) =
    ((k:ℤ) - r) * k.choose r := by
  by_cases h : r ≤ k
  · have e := Nat.choose_succ_right_eq k r
    have e' : (k.choose (r+1):ℤ) * (r+1) = (k.choose r : ℤ) * ((k:ℤ)-r) := by
      exact_mod_cast (show _ from (by exact e) : k.choose (r+1) * (r+1) = k.choose r * (k-r))
    linarith
  · simp [Nat.choose_eq_zero_of_lt (show k < r by omega),
          Nat.choose_eq_zero_of_lt (show k < r+1 by omega)]

lemma expand_weighted (k : ℕ) : weighted k = ∑ r ∈ range (k+1), wcoeff r * k.choose r := by
  let shift := fun r : ℕ => (20*(r:ℤ)*coeff (r-1)) * k.choose r
  have shifted : ∑ r ∈ range (k+1), shift r = ∑ r ∈ range (k+1), shift (r+1) := by
    have h := sum_range_succ' shift (k+1)
    rw [sum_range_succ] at h
    simpa [shift] using h
  unfold weighted
  rw [binomial_expansion, mul_sum]
  simp only [wcoeff, add_mul, sum_add_distrib]
  change _ = _ + ∑ r ∈ range (k+1), shift r
  rw [shifted]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  dsimp [shift]
  linear_combination -20 * coeff r * choose_step k r

lemma total_expand (n : ℕ) :
    total n = ∑ r ∈ range n, wcoeff r * n.choose (r+1) := by
  unfold total
  have hockey (r : ℕ) : ∑ k ∈ range n, (k.choose r : ℤ) = n.choose (r+1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ]; push_cast; ring
  calc
    _ = ∑ k ∈ range n, ∑ r ∈ range n, wcoeff r * k.choose r := by
      apply sum_congr rfl
      intro k hk
      rw [expand_weighted]
      apply sum_subset (range_mono (mem_range.mp hk))
      intro r _ hr
      simp [Nat.choose_eq_zero_of_lt (show k < r by simp only [mem_range] at hr; omega)]
    _ = _ := by
      rw [sum_comm]
      simp_rw [← mul_sum, hockey]

lemma choose_cross (n r : ℕ) : ((r:ℤ)+1) * n.choose (r+1) = (n:ℤ) * (n-1).choose r := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_one_sub_one]
    have e := Nat.add_one_mul_choose_eq n r
    exact_mod_cast (by nlinarith only [e] : (r+1) * (n+1).choose (r+1) = (n+1) * n.choose r)

lemma choose_multiple {z : ℤ} {r : ℕ} (hz : ((r:ℤ)+1) ∣ z) (n : ℕ) :
    (n:ℤ) ∣ z * n.choose (r+1) := by
  obtain ⟨b,rfl⟩ := hz
  exact ⟨b * (n-1).choose r, by linear_combination b * choose_cross n r⟩

theorem total_iff_coeff :
    (∀ n : ℕ, 1 ≤ n → (n:ℤ) ∣ total n) ↔
    (∀ r : ℕ, ((r:ℤ)+1) ∣ wcoeff r) := by
  constructor
  · intro h r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      have hd := h (r+1) (by omega)
      rw [total_expand, sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, Nat.cast_succ] at hd
      refine (Int.dvd_add_right ?_).mp hd
      apply Finset.dvd_sum
      intro t ht
      exact_mod_cast choose_multiple (ih t (mem_range.mp ht)) (r+1)
  · intro h n _
    rw [total_expand]
    exact Finset.dvd_sum fun r _ => choose_multiple (h r) n

end WeightedNewton

end

section
/-! Every power of two dividing the input divides the weighted prefix sum. -/

open Finset OeisA179524
namespace WeightedNewton

lemma dyadic_bound {j t : ℕ} (hj : 0 < j) (ht : 0 < t) (h : t ≤ 4*j+2) :
    t.factorization 2 ≤ 2*j := by
  have growth : ∀ k : ℕ, 4*(k+1)+2 < 2^(2*(k+1)+1) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2*(k+1+1)+1 = (2*(k+1)+1)+2 by omega, pow_add]
      omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hp := (Nat.ordProj_le 2 ht.ne').trans_lt (h.trans_lt (growth u))
  have hh : 2^t.factorization 2 < 2^(2*(u+1)+1) := hp
  exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh)

lemma pow_two_term {s j r : ℕ} (hj : 0 < j) (h : r+1 ≤ 4*j+2) :
    (2:ℤ)^(r+1).factorization 2 ∣ term s j := by
  have hle := dyadic_bound hj (Nat.succ_pos r) h
  have hpow : (2:ℤ)^(r+1).factorization 2 ∣ (2:ℤ)^(2*j) := pow_dvd_pow _ hle
  have he : (-4:ℤ)^j = (-1:ℤ)^j * 2^(2*j) := by rw [pow_mul, ← mul_pow]; norm_num
  unfold term
  rw [he]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _) _) _

lemma dyadic_coeff (r : ℕ) :
    (2:ℤ)^(r+1).factorization 2 ∣ wcoeff r := by
  rcases r with _ | r
  · simp [wcoeff]
  rcases r with _ | r
  · norm_num [wcoeff, coeff, term, Finset.sum_range_succ, Nat.factorization]
  have aux (s : ℕ) (hs : s = r+2 ∨ s = r+1) :
      (2:ℤ)^(r+2+1).factorization 2 ∣ coeff s := by
    apply Finset.dvd_sum
    intro j _
    by_cases h : s ≤ 4*j
    · apply pow_two_term
      · omega
      · omega
    · simp [truncated_term (r:=s) (j:=j) (Or.inr (by omega))]
  unfold wcoeff
  exact dvd_add (dvd_mul_of_dvd_right (aux _ (Or.inl rfl)) _)
    (dvd_mul_of_dvd_right (aux _ (Or.inr (by omega))) _)

end WeightedNewton

end

/-! Coordinates at a power-series expansion of the Laurent polynomial for the Newton rows. -/
noncomputable section
namespace WeightedSeries
open MvPowerSeries Finsupp

abbrev S := MvPowerSeries (Fin 3) ℤ
abbrev E := (Fin 3) →₀ ℕ
def x : S := X 0
def y : S := X 1
def z : S := X 2
def idx (a b c : ℕ) : E := single 0 a + single 1 b + single 2 c
def diag (n : ℕ) := idx n (2*n) n
def mono (a b c : ℕ) : S := monomial (idx a b c) 1
def M : S := x*y^2*z
def H : S := x*y^2*z^2 + (1-4*x^2*y^2)*(1+y^2)*(1+z)
def J : S := (1-4*x-4*x^2*y^2)*(1-4*x*y^2-4*x^2*y^2)
def G : S := J*H
def eu (i : Fin 3) (f : S) : S := X i * pderiv ℤ i f

lemma idx_eq {a b c d e f : ℕ} : idx a b c = idx d e f ↔ a=d ∧ b=e ∧ c=f := by
  constructor
  · intro h
    have h₀ := DFunLike.congr_fun h (0:Fin 3)
    have h₁ := DFunLike.congr_fun h (1:Fin 3)
    have h₂ := DFunLike.congr_fun h (2:Fin 3)
    simpa [idx] using And.intro h₀ (And.intro h₁ h₂)
  · rintro ⟨rfl,rfl,rfl⟩; rfl

lemma idx_add (a b c d e f : ℕ) : idx a b c + idx d e f = idx (a+d) (b+e) (c+f) := by
  simp only [idx, Finsupp.single_add]; abel

lemma xyz (a b c : ℕ) : x^a*y^b*z^c = mono a b c := by
  simp only [x,y,z,X_pow_eq,monomial_mul_monomial,one_mul,mono,idx]

lemma diag_shift (n k : ℕ) (f : S) :
    coeff (diag (k+n)) (M^k*f) = coeff (diag n) f := by
  have e : M^k = mono k (2*k) k := by
    simp only [M, mul_pow, pow_mul, ← xyz]
  have hd : diag (k+n) = diag k + diag n := by
    simp [diag, idx_add, Nat.mul_add]
  rw [e, hd]
  simpa [mono,diag] using coeff_add_monomial_mul (diag k) (diag n) f (1:ℤ)

lemma coeff_eu (i : Fin 3) (a : E) (f : S) :
    coeff a (eu i f) = (a i : ℤ) * coeff a f := by
  classical
  rw [eu,X_def, coeff_monomial_mul]
  by_cases hi : a i = 0
  · have h : ¬Finsupp.single i 1 ≤ a := fun hh => by simpa [hi] using hh i
    simp [h,hi]
  · have h : Finsupp.single i 1 ≤ a := by
      intro j
      change (Finsupp.single i 1 : E) j ≤ a j
      by_cases hij : i = j
      · subst j; simpa only [Finsupp.single_eq_same] using Nat.one_le_iff_ne_zero.mpr hi
      · rw [Finsupp.single_eq_of_ne (Ne.symm hij)]; exact Nat.zero_le _
    rw [if_pos h,one_mul,coeff_pderiv,tsub_add_cancel_of_le h]
    simp only [coe_tsub,Pi.sub_apply,single_eq_same]
    rw [Nat.cast_sub (by omega : 1 ≤ a i)]
    push_cast
    ring

lemma eu_prod (i : Fin 3) (a b : S) : eu i (a*b) = eu i a*b + a*eu i b := by
  simp only [eu, Derivation.leibniz, smul_eq_mul]
  ring

lemma eu_pow (i : Fin 3) (a : S) (n : ℕ) :
    eu i (a^n) = n * (a^(n-1)*eu i a) := by
  simp only [eu,pderiv_pow]; ring

lemma diag_dvd (n : ℕ) (i : Fin 3) (A f : S) :
    (n:ℤ) ∣ coeff (diag n) (A^n * eu i f) := by
  let t : ℕ := if i=1 then 2 else 1
  have hd : diag n i = n*t := by fin_cases i <;> simp [t,diag,idx,mul_comm]
  have e := congrArg (coeff (diag n)) (eu_prod i (A^n) f)
  rw [coeff_eu, hd, Nat.cast_mul, map_add, eu_pow] at e
  have castmul (a : ℕ) (b : S) : coeff (diag n) ((a:S)*b) = a*coeff (diag n) b := by
    simpa only [nsmul_eq_mul] using map_nsmul (coeff (diag n) (R:=ℤ)) a b
  rw [mul_assoc (n:S), castmul] at e
  exact ⟨(t:ℤ)*coeff (diag n) (A^n*f) - coeff (diag n) (A^(n-1)*eu i A*f), by linear_combination -e⟩

end WeightedSeries

end

/-! The diagonal of the polynomial H gives the Newton coefficients of the original sum. -/
noncomputable section
namespace WeightedSeries
open Finset MvPowerSeries
open WeightedNewton (term)

-- A product of four monomials in the expansion of H^r.
private lemma select {r l i j k : ℕ} (hl : l ≤ r) (hi : i ≤ l) (_hj : j ≤ l) (hk : k ≤ l) :
    MvPowerSeries.coeff (diag r)
      (((-4*x^2*y^2)^i * (l.choose i : S)) *
       ((y^2)^j * (l.choose j : S)) *
       (z^(l-k) * (l.choose k : S)) *
       ((x*y^2*z^2)^(r-l)) * (r.choose l : S)) =
    if 2*i=l ∧ j=i ∧ k=r-l then
      (-4:ℤ)^i * ((l.choose i : ℤ))^2 * l.choose (r-l) * r.choose l else 0 := by
  let scalar : ℤ := (-4:ℤ)^i * l.choose i * l.choose j * l.choose k * r.choose l
  have eq : ((-4*x^2*y^2)^i * (l.choose i : S)) *
       ((y^2)^j * (l.choose j : S)) * (z^(l-k) * (l.choose k : S)) *
       ((x*y^2*z^2)^(r-l)) * (r.choose l : S) =
       (scalar:S)*mono (2*i+(r-l)) (2*i+2*j+2*(r-l)) (l-k+2*(r-l)) := by
    dsimp [scalar]
    rw [← xyz]
    push_cast
    simp only [mul_pow, pow_add, pow_mul]
    ring
  rw [eq, show (scalar:S) = MvPowerSeries.C scalar by simp, coeff_C_mul, mono, coeff_monomial]
  have cond : diag r = idx (2*i+(r-l)) (2*i+2*j+2*(r-l)) (l-k+2*(r-l)) ↔
      2*i=l ∧ j=i ∧ k=r-l := by
    rw [diag,idx_eq]; omega
  rw [if_congr cond rfl rfl]
  split_ifs with h
  · rcases h with ⟨_,rfl,rfl⟩
    dsimp [scalar]; ring
  · ring

set_option maxHeartbeats 1000000 in
private lemma inner {r l : ℕ} (hl : l ≤ r) :
    MvPowerSeries.coeff (diag r)
      (((1-4*x^2*y^2)*(1+y^2)*(1+z))^l * (x*y^2*z^2)^(r-l) * (r.choose l : S)) =
    ∑ i ∈ range (r+1), if 2*i=l then term r i else 0 := by
  have expand₁ : (1-4*x^2*y^2)^l =
      ∑ i ∈ range (l+1), (-4*x^2*y^2)^i*(l.choose i:S) := by
    rw [show (1-4*x^2*y^2:S)=(-4*x^2*y^2)+1 by ring, add_pow]
    simp
  have expand₂ : (1+y^2)^l = ∑ j ∈ range (l+1), (y^2)^j*(l.choose j:S) := by
    rw [add_comm,add_pow]; simp
  have expand₃ : (1+z)^l = ∑ k ∈ range (l+1), z^(l-k)*(l.choose k:S) := by
    rw [add_pow]; simp
  rw [mul_pow, mul_pow, expand₁, expand₂, expand₃]
  simp_rw [sum_mul]
  simp_rw [mul_sum]
  simp only [sum_mul,map_sum]
  calc
    _ = ∑ i ∈ range (l+1), ∑ k ∈ range (l+1), ∑ j ∈ range (l+1),
        if 2*i=l ∧ j=i ∧ k=r-l then
          (-4:ℤ)^i*(l.choose i:ℤ)^2*l.choose (r-l)*r.choose l else 0 := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro j hj
      exact select hl (mem_range_succ_iff.mp hi) (mem_range_succ_iff.mp hj) (mem_range_succ_iff.mp hk)
    _ = ∑ i ∈ range (l+1), if 2*i=l then term r i else 0 := by
      apply sum_congr rfl
      intro i hi
      by_cases h : 2*i=l
      · subst l
        by_cases he : r-2*i ≤ 2*i
        · simp [term, ite_and, mul_comm, mul_left_comm, mul_assoc,
            show i ≤ i*2 by omega, show r ≤ i*2+i*2 by omega]
        · simp [term, Nat.choose_eq_zero_of_lt (show 2*i < r-2*i by omega)]
      · simp [h]
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro i _ hi
      have hh : 2*i ≠ l := by simp only [mem_range] at hi; omega
      simp [hh]

theorem diagonal_coeff (r : ℕ) : MvPowerSeries.coeff (diag r) (H^r) = WeightedNewton.coeff r := by
  rw [H,add_comm,add_pow,map_sum]
  calc
    _ = ∑ l ∈ range (r+1), ∑ i ∈ range (r+1), if 2*i=l then term r i else 0 := by
      apply sum_congr rfl
      intro l hl
      exact inner (mem_range_succ_iff.mp hl)
    _ = _ := by
      rw [sum_comm]
      unfold WeightedNewton.coeff
      apply sum_congr rfl
      intro i hi
      by_cases h : 2*i ≤ r
      · simp [h]
      · simp [WeightedNewton.truncated_term (j:=i) (r:=r) (Or.inl (by omega))]

end WeightedSeries

end

/-! A rational certificate for twice the required period. The common denominator
has constant coefficient one in the chosen coordinates. -/
noncomputable section
open MvPowerSeries
namespace WeightedSeries
def nx : S :=
  -z*(4*x^2*y^2-1) * (16*x^4*y^4*(y^2+1) + 16*x^3*y^2*(y^4+2*y^2-1)
    - 4*x*(y^4-2*y^2-1) - (y^2+1))

def ny : S := 4*x*z*(y^2-1)*(y^2+1)*(4*x^2*y^2-1)^2

def nz : S :=
  (1-64*x^6*y^6)*(y^2+1)*(z+1) +
  2*x*(1+16*x^4*y^4)*(2*(y^4+1)*(z+1)-y^2*(7*z+6)) +
  4*x^2*y^2*(1-4*x^2*y^2)*(y^2+1)*(3*z+5) -
  16*x^3*y^2*(2*(y^4+1)*(z+1)+7*y^2*(z+2))

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 8000 in
theorem certificate :
    (eu 0 nx*G - nx*eu 0 G) + (eu 1 ny*G - ny*eu 1 G) +
      (eu 2 nz*G - nz*eu 2 G) = (6*H*M+40*M^2)*J^2 := by
  have d2 (i : Fin 3) : (pderiv ℤ i) (2:S) = 0 := (pderiv ℤ i).map_natCast 2
  have d3 (i : Fin 3) : (pderiv ℤ i) (3:S) = 0 := (pderiv ℤ i).map_natCast 3
  have d4 (i : Fin 3) : (pderiv ℤ i) (4:S) = 0 := (pderiv ℤ i).map_natCast 4
  have d5 (i : Fin 3) : (pderiv ℤ i) (5:S) = 0 := (pderiv ℤ i).map_natCast 5
  have d6 (i : Fin 3) : (pderiv ℤ i) (6:S) = 0 := (pderiv ℤ i).map_natCast 6
  have d7 (i : Fin 3) : (pderiv ℤ i) (7:S) = 0 := (pderiv ℤ i).map_natCast 7
  have d16 (i : Fin 3) : (pderiv ℤ i) (16:S) = 0 := (pderiv ℤ i).map_natCast 16
  have d64 (i : Fin 3) : (pderiv ℤ i) (64:S) = 0 := (pderiv ℤ i).map_natCast 64
  simp only [eu,nx,ny,nz,G,J,H,M,x,y,z,Derivation.leibniz,smul_eq_mul,map_add,map_sub,
    map_neg,pderiv_pow,d2,d3,d4,d5,d6,d7,d16,d64,Derivation.map_one_eq_zero,
    pderiv_X_self,pderiv_X_of_ne (by decide : (1:Fin 3) ≠ 0),
    pderiv_X_of_ne (by decide : (2:Fin 3) ≠ 0),
    pderiv_X_of_ne (by decide : (0:Fin 3) ≠ 1),
    pderiv_X_of_ne (by decide : (2:Fin 3) ≠ 1),
    pderiv_X_of_ne (by decide : (0:Fin 3) ≠ 2),
    pderiv_X_of_ne (by decide : (1:Fin 3) ≠ 2)]
  ring

theorem twice_dvd (n : ℕ) (hn : 2 ≤ n) :
    (n:ℤ) ∣ coeff (diag n) (H^(n-2)*(6*H*M+40*M^2)) := by
    let g := invOfUnit G (1:ℤˣ)
    have hg : G*g=1 := mul_invOfUnit _ _ (by simp [G,J,H,x,y,z])
    have ei (i : Fin 3) (N : S) : eu i (N*g) = (eu i N * G-N*eu i G)*g^2 := by
      have eg := (pderiv ℤ i).leibniz_of_mul_eq_one (mul_comm G g ▸ hg : g*G=1)
      simp only [eu, Derivation.leibniz,smul_eq_mul,eg]
      linear_combination - (X i * pderiv ℤ i N * g) * hg
    have perm : H^2 * (eu 0 (nx*g)+eu 1 (ny*g)+eu 2 (nz*g)) = 6*H*M+40*M^2 := by
      simp_rw [ei]
      rw [← add_mul, ← add_mul, certificate]
      calc
        _ = (6*H*M+40*M^2) * (G*g)^2 := by unfold G; ring
        _ = _ := by rw [hg]; ring
    have final :
        H^(n-2)*(6*H*M+40*M^2) =
          H^n*eu 0 (nx*g)+H^n*eu 1 (ny*g)+H^n*eu 2 (nz*g) := by
      rw [← perm, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
      ring
    rw [final, map_add, map_add]
    exact dvd_add (dvd_add (diag_dvd n 0 H _) (diag_dvd n 1 H _)) (diag_dvd n 2 H _)

end WeightedSeries

end

/-! The integral period certificate gives twice the desired divisibility.
The direct two-adic estimate removes the factor two. -/
noncomputable section
open WeightedNewton WeightedSeries MvPowerSeries

namespace WeightedSolution

lemma twice_row (r : ℕ) : ((r:ℤ)+1) ∣ 2*(3*WeightedNewton.coeff r+20*WeightedNewton.coeff (r-1)) := by
  cases r with
  | zero => simp
  | succ s =>
    have h := twice_dvd (s+2) (by omega)
    rw [show s+2-2=s by omega] at h
    have e : H^s*(6*H*M+40*M^2) = 6*(M^1*H^(s+1)) + 40*(M^2*H^s) := by
      rw [pow_succ]; ring
    have shift₁ : MvPowerSeries.coeff (diag (s+2)) (M^1*H^(s+1)) = WeightedNewton.coeff (s+1) := by
      rw [show s+2=1+(s+1) by omega,diag_shift,diagonal_coeff]
    have shift₂ : MvPowerSeries.coeff (diag (s+2)) (M^2*H^s) = WeightedNewton.coeff s := by
      rw [show s+2=2+s by omega,diag_shift,diagonal_coeff]
    have lin (b : ℕ) (f : S) : MvPowerSeries.coeff (diag (s+2)) ((b:S)*f) =
        (b:ℤ)*MvPowerSeries.coeff (diag (s+2)) f := by
      simpa only [nsmul_eq_mul] using map_nsmul (MvPowerSeries.coeff (diag (s+2)) (R:=ℤ)) b f
    rw [e,map_add,show (6:S)=((6:ℕ):S) by rfl,lin,show (40:S)=((40:ℕ):S) by rfl,lin,shift₁,shift₂] at h
    have hd : (s+2:ℤ) ∣ 6*WeightedNewton.coeff (s+1)+40*WeightedNewton.coeff s := by
      simpa using h
    simp only [Nat.cast_succ, Nat.add_one_sub_one]
    convert hd using 1 <;> ring

lemma cancel_two {m : ℕ} (hm : 0 < m) {v : ℤ}
    (h₁ : (m:ℤ) ∣ 2*v) (h₂ : (2:ℤ)^m.factorization 2 ∣ v) : (m:ℤ) ∣ v := by
  by_cases hv : v=0
  · simp [hv]
  apply Int.dvd_natAbs.mp
  apply Int.natCast_dvd_natCast.mpr
  have hza : v.natAbs ≠ 0 := by simpa using hv
  apply (Nat.factorization_prime_le_iff_dvd hm.ne' hza).mp
  intro p hp
  by_cases h : p=2
  · subst p
    apply (Nat.prime_two.pow_dvd_iff_le_factorization hza).mp
    exact_mod_cast Int.dvd_natAbs.mpr h₂
  · have hab : m ∣ 2*v.natAbs := by
      have := Int.dvd_natAbs.mpr h₁
      rw [Int.natAbs_mul] at this
      exact_mod_cast this
    have he := (Nat.factorization_le_iff_dvd hm.ne' (Nat.mul_ne_zero (by decide) hza)).mpr hab p
    rw [Nat.factorization_mul (by decide) hza, Finsupp.add_apply, Nat.prime_two.factorization,
      Finsupp.single_eq_of_ne h, zero_add] at he
    exact he

lemma row_dvd (r : ℕ) : ((r:ℤ)+1) ∣ wcoeff r := by
  have e : 2*wcoeff r =
      ((r:ℤ)+1)*(40*(WeightedNewton.coeff r+WeightedNewton.coeff (r-1))) -
      2*(3*WeightedNewton.coeff r+20*WeightedNewton.coeff (r-1)) := by unfold wcoeff; ring
  have h : ((r:ℤ)+1) ∣ 2*wcoeff r := by rw [e]; exact dvd_sub (dvd_mul_right ..) (twice_row r)
  simpa only [Nat.cast_succ] using cancel_two (m:=r+1) (by omega)
    (by simpa only [Nat.cast_succ] using h) (dyadic_coeff r)

end WeightedSolution

open OeisA179524 in
theorem soak_solution (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) ∣ ∑ k ∈ Finset.range n, ((20 * (k : ℤ) + 17) * a k) :=
  total_iff_coeff.mpr WeightedSolution.row_dvd n hn

end
