-- OeisA179524.conjecture3: proof of the statement in google-deepmind/formal-conjectures
-- at revision 2a315101d438a68c0ebdf22b7485ac731624efed.
-- Statement: https://github.com/google-deepmind/formal-conjectures/blob/2a315101d438a68c0ebdf22b7485ac731624efed/FormalConjectures/OEIS/179524.lean
-- Written by gpt-6.2-astra running unattended, 2026-11-26. Checked by the Lean kernel
-- against that exact statement, standard axioms only. Reviews: https://glimmerindex.com/proofs/oeis-a179524-conjecture3

import FormalConjectures.OEIS.«179524»
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Polynomial.Homogenize

/-!
# The inert-prime branch of Sun's congruence for W_k(1,-4)

The statement is the last branch of Zhi-Wei Sun, *On Apéry numbers and generalized central
trinomial coefficients*, Conjecture 5.8(i), https://arxiv.org/html/1006.2776v11.

The polynomial certificate below is a change of coordinates of the norm-five map in
Oleksiy Babanskyy, *Sun's supercongruence for two Apéry-like binomial sums at
discriminant −20*, https://hexagonmath.org/2611.00551v1, equations (35)–(37).
That paper also provides the differential-invariant lifting strategy for related sums.
The reduction from the A179524 double sum, the reversed-polynomial identity, and
the assembly below connect those ingredients to the present statement.
-/

section
/-! Prime-square reduction of the sum in OEIS A179524. -/

open OeisA179524 Finset
namespace A179524Reduction

-- These five binomial lemmas and the sum reordering are from the October conjecture 5 pass.
theorem choose_product (n j : ℕ) :
    n.choose j * (n - j).choose j = n.choose (2 * j) * (2 * j).choose j := by
  have h := Nat.choose_mul (n := n) (k := 2 * j) (s := j) (by omega)
  simpa only [show 2 * j - j = j by omega] using h.symm

theorem a_rewrite (n : ℕ) :
    a n = ∑ j ∈ Finset.range (n + 1),
      (-4 : ℤ) ^ j * (n.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 := by
  unfold a
  apply Finset.sum_congr rfl
  intro j _
  have h : (n.choose j : ℤ) * ((n - j).choose j : ℤ) =
      (n.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ) := by
    exact_mod_cast choose_product n j
  calc
    _ = (-4 : ℤ) ^ j * ((n.choose j : ℤ) * ((n - j).choose j : ℤ)) ^ 2 := by ring
    _ = _ := by rw [h]; ring


theorem a_extend (N n : ℕ) (hn : n < N) :
    a n = ∑ j ∈ Finset.range N,
      (-4 : ℤ) ^ j * (n.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 := by
  rw [a_rewrite]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j _ hj
  have hnj : n < 2 * j := by simp only [Finset.mem_range] at hj; omega
  simp [Nat.choose_eq_zero_of_lt hnj]

theorem sum_a_reorder (N : ℕ) :
    (∑ k ∈ Finset.range N, a k) =
      ∑ j ∈ Finset.range N,
        (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
          ∑ k ∈ Finset.range N, (k.choose (2 * j) : ℤ) ^ 2 := by
  calc
    _ = ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (-4 : ℤ) ^ j * (k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k hk
      exact a_extend N k (Finset.mem_range.mp hk)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring


theorem desc_reflect {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    (descPochhammer R m).eval ((m : R) - 1 - x) =
      (-1 : R) ^ m * (descPochhammer R m).eval x := by
  rw [descPochhammer_eval_eq_ascPochhammer]
  have he : (m : R) - 1 - x - m + 1 = -x := by ring
  rw [he, ascPochhammer_eval_neg_eq_descPochhammer]


theorem negative_binomial_zmod (p a b : ℕ) [hp : Fact p.Prime]
    (ha : a < p) (hb : b < p) :
    ((p - 1 - a).choose b : ZMod p) =
      (-1 : ZMod p) ^ b * ((a + b).choose b : ZMod p) := by
  have hf : (b.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
    omega
  apply mul_left_cancel₀ hf
  have he (n : ℕ) : (b.factorial : ZMod p) * (n.choose b : ZMod p) =
      (descPochhammer (ZMod p) b).eval (n : ZMod p) := by
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
  rw [he]
  have hn : ((p - 1 - a : ℕ) : ZMod p) =
      (b : ZMod p) - 1 - (a + b : ℕ) := by
    have hap : a ≤ p - 1 := by omega
    rw [Nat.cast_sub hap, Nat.cast_sub hp.out.one_le, Nat.cast_add]
    have hpz : (p : ZMod p) = 0 := by simp
    rw [hpz]
    ring
  rw [hn, desc_reflect]
  rw [← he]
  ring


theorem small_cast_unit_prime_sq (p n : ℕ) [hp : Fact p.Prime]
    (hn0 : 0 < n) (hnp : n < p) : IsUnit (n : ZMod (p ^ 2)) := by
  apply (ZMod.isUnit_iff_coprime n (p ^ 2)).mpr
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply hp.out.coprime_iff_not_dvd.mpr
  intro hd
  have := Nat.le_of_dvd hn0 hd
  omega



/-- The convolution of the sequences with generating function (1-X)^(-m-1). -/
theorem shifted_convolution (m d : ℕ) :
    (∑ k ∈ range (d+1),
      ((m+k).choose m : ℤ) * ((m+(d-k)).choose m : ℤ)) =
      ((2*m+1+d).choose (2*m+1) : ℤ) := by
  have h := congrArg (fun u : (PowerSeries ℤ)ˣ => PowerSeries.coeff d (u : PowerSeries ℤ))
    (PowerSeries.invOneSubPow_add ℤ (m+1) (m+1))
  rw [show m+1+(m+1) = (2*m+1)+1 by omega] at h
  simpa only [Units.val_mul, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    using h.symm

theorem square_mod_prime_sq {p : ℕ} {a b : ℤ}
    (h : (a : ZMod p) = (b : ZMod p)) :
    ((a-b : ℤ) : ZMod (p^2)) ^ 2 = 0 := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b a p).mp h.symm
  rw [ht, Int.cast_mul, Int.cast_natCast, mul_pow]
  have hz : (p : ZMod (p^2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hz, zero_mul]

theorem square_sum_reflection (p m : ℕ) [hp : Fact p.Prime] (hp2 : 2 < p) (hm : m < p) :
    (∑ k ∈ range p, (k.choose m : ZMod (p^2)) ^ 2) =
      (-1 : ZMod (p^2)) ^ m * ((p+m).choose (2*m+1) : ZMod (p^2)) := by
  let d := p-1-m
  let x (k : ℕ) : ZMod (p^2) := ((m+k).choose m : ZMod (p^2))
  let s : ZMod (p^2) := (-1)^m
  have hs : s^2 = 1 := by
    dsimp [s]
    rw [← pow_mul, mul_comm m 2, pow_mul]
    norm_num
  have hpair (k : ℕ) (hk : k ∈ range (d+1)) :
      (x (d-k) - s * x k)^2 = 0 := by
    have hkd : k ≤ d := by simpa using hk
    have hpk : k < p := by dsimp [d] at hkd; omega
    have he : m + (d-k) = p-1-k := by dsimp [d] at *; omega
    have h := negative_binomial_zmod p k m hpk hm
    rw [← he, Nat.add_comm k m] at h
    have hz := square_mod_prime_sq (p := p)
      (a := ((m+(d-k)).choose m : ℤ)) (b := (-1 : ℤ)^m * ((m+k).choose m : ℤ))
      (by push_cast; exact h)
    push_cast at hz
    exact hz
  have hcross :
      (∑ k ∈ range (d+1), x k * x (d-k)) = ((p+m).choose (2*m+1) : ZMod (p^2)) := by
    have hh := congrArg (fun n : ℤ => (n : ZMod (p^2))) (shifted_convolution m d)
    have he : 2*m+1+d=p+m := by dsimp [d]; omega
    simpa only [he, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hh
  have hsum := Finset.sum_congr rfl hpair
  have hterm (k : ℕ) :
      (x (d-k) - s * x k)^2 = x (d-k)^2 + x k^2 - (2*s) * (x k*x (d-k)) := by
    linear_combination x k ^ 2 * hs
  simp_rw [hterm] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross] at hsum
  have hrev := Finset.sum_range_reflect (fun k => x k ^ 2) (d+1)
  simp only [Nat.add_sub_cancel] at hrev
  rw [hrev] at hsum
  simp only [Finset.sum_const_zero] at hsum
  have htrunc : (∑ k ∈ range p, (k.choose m : ZMod (p^2))^2) =
      ∑ k ∈ range (d+1), x k^2 := by
    rw [show range p = range (m + (d+1)) by congr 1; dsimp [d]; omega, Finset.sum_range_add]
    have hzero : (∑ k ∈ range m, (k.choose m : ZMod (p^2)) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
    rw [hzero, zero_add]
  rw [htrunc]
  apply (small_cast_unit_prime_sq p 2 (by decide) hp2).mul_left_cancel
  change 2 * _ = 2 * (s * _)
  linear_combination hsum


/-- Removing the inner sum leaves a single integer polynomial, also valid when 4j+1 = p. -/
def transformed (p : ℕ) : ℤ :=
  ∑ j ∈ range (p/2+1), (-4 : ℤ)^j * ((2*j).choose j : ℤ)^2 *
    ((p+2*j).choose (4*j+1) : ℤ)

theorem sum_transform (p : ℕ) [hp : Fact p.Prime] (hp2 : 2 < p) :
    (∑ k ∈ range p, a k) ≡ transformed p [ZMOD (p : ℤ)^2] := by
  have hpodd : p % 2 = 1 := hp.out.mod_two_eq_one_iff_ne_two.mpr (by omega)
  rw [sum_a_reorder]
  have hcut : (∑ j ∈ range p, (-4 : ℤ)^j * ((2*j).choose j : ℤ)^2 *
        ∑ k ∈ range p, (k.choose (2*j) : ℤ)^2) =
      ∑ j ∈ range (p/2+1), (-4 : ℤ)^j * ((2*j).choose j : ℤ)^2 *
        ∑ k ∈ range p, (k.choose (2*j) : ℤ)^2 := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    have hj' : p ≤ 2*j := by simp only [Finset.mem_range] at hj; omega
    have hz : (∑ k ∈ range p, (k.choose (2*j) : ℤ)^2) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp [Nat.choose_eq_zero_of_lt ((Finset.mem_range.mp hk).trans_le hj')]
    rw [hz, mul_zero]
  rw [hcut, transformed, ← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ p/2 := by simpa using hj
  have h := square_sum_reflection p (2*j) hp2 (by omega)
  rw [pow_mul, show (-1 : ZMod (p^2)) ^ 2 = 1 by norm_num, one_pow, one_mul,
    show 2*(2*j)+1=4*j+1 by omega] at h
  rw [h]

end A179524Reduction

end

section
/-! A backwards recurrence with unit pivots for the transformed coefficients. -/
namespace A179524Reduction

def c (p k : ℕ) : ℕ := (2*k).choose k ^ 2 * (p+2*k).choose (4*k+1)

private theorem choose_step (N r : ℕ) :
    (N+2).choose (r+4) * (r+4)*(r+3)*(r+2)*(r+1) =
      N.choose r * (N+2)*(N+1)*(N-r)*(N-(r+1)) := by
  have h₁ := Nat.add_one_mul_choose_eq (N+1) (r+3)
  have h₂ := Nat.add_one_mul_choose_eq N (r+2)
  have h₃ := Nat.choose_succ_right_eq N (r+1)
  have h₄ := Nat.choose_succ_right_eq N r
  calc
    _ = (N+2) * (((N+1).choose (r+3) * (r+3))*(r+2)*(r+1)) := by rw [← h₁]; ring
    _ = (N+2)*(N+1) * ((N.choose (r+2)*(r+2))*(r+1)) := by rw [← h₂]; ring
    _ = (N+2)*(N+1)*(N-(r+1))*(N.choose (r+1)*(r+1)) := by rw [h₃]; ring
    _ = _ := by rw [h₄]; ring

set_option maxHeartbeats 800000 in
theorem recurrence (p k : ℕ) [hp : Fact p.Prime] (hk : 2*(k+1)<p) :
    let j : ZMod (p^2) := k+1
    j*(4*j-1)*(4*j+1)*(c p (k+1) : ZMod (p^2)) =
      2*(2*j-1)^3*(c p k : ZMod (p^2)) := by
  let R := ZMod (p^2)
  let j : R := (k : ZMod (p^2))+1
  let A : R := ((2*(k+1)).choose (k+1) : ZMod (p^2))
  let B : R := ((2*k).choose k : ZMod (p^2))
  let C : R := ((p+2*k).choose (4*k+1) : ZMod (p^2))
  let D : R := ((p+2*(k+1)).choose (4*(k+1)+1) : ZMod (p^2))
  have hab : j*A = 2*(2*j-1)*B := by
    have h := congrArg (fun z : ℕ => (z : ZMod (p^2))) (Nat.succ_mul_centralBinom_succ k)
    simp only [Nat.centralBinom, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
    dsimp [j,A,B,R]
    linear_combination h
  have hcd :
      D*(4*j+1)*(4*j)*(4*j-1)*(4*j-2) =
        C*((p : ZMod (p^2))+2*j)*((p : ZMod (p^2))+2*j-1)*
        ((p : ZMod (p^2))-(2*j-1))*((p : ZMod (p^2))-2*j) := by
    have h := choose_step (p+2*k) (4*k+1)
    rw [show p+2*k+2=p+2*(k+1) by omega, show 4*k+1+4=4*(k+1)+1 by omega] at h
    have h' := congrArg (fun z : ℕ => (z : ZMod (p^2))) h
    simp only [Nat.cast_mul, Nat.cast_sub (show 4*k+1 ≤ p+2*k by omega),
      Nat.cast_sub (show 4*k+1+1 ≤ p+2*k by omega), Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h'
    dsimp [C,D,R,j]
    linear_combination h'
  have hz : (p : ZMod (p^2))^2=0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hu (m : ℕ) (h₀ : 0 < m) (h₁ : m < p) := small_cast_unit_prime_sq p m h₀ h₁
  have hj : IsUnit j := by simpa [j,R] using hu (k+1) (by omega) (by omega)
  have ho : IsUnit (2*j-1) := by
    convert hu (2*k+1) (by omega) (by omega) using 1 <;> dsimp [j,R] <;> push_cast <;> ring
  have h2 : IsUnit (2 : ZMod (p^2)) := by simpa using hu 2 (by decide) (by omega)
  have hsmall : 2*(4*j+1)*(4*j-1)*D = C*j*(2*j-1) := by
    apply (((h2.mul h2).mul hj).mul ho).mul_left_cancel
    linear_combination hcd + C * ((p : ZMod (p^2))^2 - (2*j)^2 - (2*j-1)^2) * hz
  simp only [c, Nat.cast_mul, Nat.cast_pow]
  change j*(4*j-1)*(4*j+1)*(A^2*D) = 2*(2*j-1)^3*(B^2*C)
  apply h2.mul_left_cancel
  linear_combination j*A^2 * hsmall + C*(2*j-1)*(j*A+2*(2*j-1)*B) * hab

end A179524Reduction

end

/-! A differential equation for the transformed polynomial and its quadratic invariant. -/
noncomputable section

open Polynomial Finset

namespace A179524Reduction

variable {R : Type*} [CommRing R]

def poly (p : ℕ) (R : Type*) [CommRing R] : R[X] :=
  ∑ k ∈ range (p/2+1), monomial k (c p k : R)

theorem coeff_poly (p k : ℕ) : (poly p R).coeff k = if k ≤ p/2 then (c p k : R) else 0 := by
  classical
  simp [poly, coeff_monomial]

def θ (Y : R[X]) : R[X] := X*Y.derivative

@[simp] theorem coeff_θ (Y : R[X]) (k : ℕ) : (θ Y).coeff k = (k : R) * Y.coeff k := by
  cases k with
  | zero => simp [θ]
  | succ k => rw [θ, coeff_X_mul, coeff_derivative]; push_cast; ring

@[simp] theorem θ_add (U V : R[X]) : θ (U+V) = θ U + θ V := by simp [θ, mul_add]
@[simp] theorem θ_sub (U V : R[X]) : θ (U-V) = θ U - θ V := by simp [θ, mul_sub]
@[simp] theorem θ_mul (U V : R[X]) : θ (U*V) = θ U * V + U * θ V := by
  simp only [θ, derivative_mul]; ring
@[simp] theorem θ_X : θ (X : R[X]) = X := by simp [θ]
@[simp] theorem θ_natCast (n : ℕ) : θ (n : R[X]) = 0 := by simp [θ]
@[simp] theorem θ_ofNat (n : ℕ) [n.AtLeastTwo] : θ (ofNat(n) : R[X]) = 0 := by simp [θ]
@[simp] theorem θ_square (U : R[X]) : θ (U^2) = 2*U*θ U := by rw [sq, θ_mul]; ring

def core₀ (Y : R[X]) := 16*θ (θ (θ Y)) - θ Y
def core₁ (Y : R[X]) := 16*θ (θ (θ Y)) + 24*θ (θ Y) + 12*θ Y + 2*Y
def op (Y : R[X]) := core₀ Y - X*core₁ Y

lemma coeff_core₀ (Y : R[X]) (k : ℕ) :
    (core₀ Y).coeff k = (k : R)*(4*k-1)*(4*k+1)*Y.coeff k := by
  simp [core₀, ← C_ofNat, coeff_C_mul]; ring
lemma coeff_core₁ (Y : R[X]) (k : ℕ) :
    (core₁ Y).coeff k = 2*(2*(k:R)+1)^3*Y.coeff k := by
  simp [core₁, ← C_ofNat, coeff_C_mul]; ring

theorem op_poly (p : ℕ) [hp : Fact p.Prime] (hp2 : 2<p) :
    op (poly p (ZMod (p^2))) = 0 := by
  have hodd := hp.out.mod_two_eq_one_iff_ne_two.mpr (show p ≠ 2 by omega)
  ext k
  cases k with
  | zero => simp [op, coeff_core₀]
  | succ k =>
    rw [op, coeff_sub, coeff_X_mul, coeff_core₀, coeff_core₁, coeff_zero, sub_eq_zero,
      coeff_poly, coeff_poly]
    by_cases hk : k+1 ≤ p/2
    · rw [if_pos hk, if_pos (by omega)]
      have h := recurrence p k (by omega)
      push_cast
      convert h using 1 <;> push_cast <;> ring
    · rw [if_neg hk, mul_zero]
      by_cases h : k=p/2
      · rw [if_pos h.le]
        have hkp : 2*k+1 = p := by omega
        have hz : (2*(k : ZMod (p^2))+1)^2=0 := by
          have he : 2*(k : ZMod (p^2))+1 = (p : ZMod (p^2)) := by
            simpa using congrArg (fun z : ℕ => (z : ZMod (p^2))) hkp
          rw [he, ← Nat.cast_pow, ZMod.natCast_self]
        rw [pow_succ _ 2, hz]; ring
      · rw [if_neg (by omega), mul_zero]

def inv₀ (Y : R[X]) := 32*Y*θ (θ Y) - 16*(θ Y)^2 - Y^2
def inv₁ (Y : R[X]) := 32*Y*θ (θ Y) - 16*(θ Y)^2 + 16*Y*θ Y + 4*Y^2
def invariant (Y : R[X]) := inv₀ Y - X*inv₁ Y

theorem θ_invariant (Y : R[X]) : θ (invariant Y) = 2*Y*op Y := by
  simp only [invariant, inv₀, inv₁, op, core₀, core₁, θ_add, θ_sub, θ_mul, θ_X,
    θ_ofNat, θ_square]
  ring

end A179524Reduction

end

/-! Coefficientwise vanishing of the invariant at prime-square precision. -/
noncomputable section
open Polynomial
namespace A179524Reduction

variable {R : Type*} [CommRing R]

lemma natDegree_θ_le (Y : R[X]) : (θ Y).natDegree ≤ Y.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_θ, coeff_eq_zero_of_natDegree_lt hk, mul_zero]

lemma inv_bound (Y : R[X]) (n : ℕ) (hy : Y.natDegree ≤ n) :
    (inv₀ Y).natDegree ≤ n+n ∧ (inv₁ Y).natDegree ≤ n+n := by
  have ha := (natDegree_θ_le Y).trans hy
  have hb := (natDegree_θ_le (θ Y)).trans ha
  constructor <;> simp only [inv₀, inv₁] <;> compute_degree <;> omega

lemma inv₁_top (Y : R[X]) (n : ℕ) (hy : Y.natDegree ≤ n) :
    (inv₁ Y).coeff (n+n) = 4*(2*(n:R)+1)^2*(Y.coeff n)^2 := by
  have ha := (natDegree_θ_le Y).trans hy
  have hb := (natDegree_θ_le (θ Y)).trans ha
  simp only [inv₁, sq, mul_assoc, coeff_add, coeff_sub, ← C_ofNat, coeff_C_mul,
    coeff_mul_add_eq_of_natDegree_le hy hb, coeff_mul_add_eq_of_natDegree_le ha ha,
    coeff_mul_add_eq_of_natDegree_le hy ha, coeff_mul_add_eq_of_natDegree_le hy hy, coeff_θ]
  ring

lemma poly_degree (p : ℕ) : (poly p R).natDegree ≤ p/2 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by simp [coeff_poly, Nat.not_le.mpr hk]

theorem invariant_poly (p : ℕ) [hp : Fact p.Prime] (hp2 : 2 < p) :
    invariant (poly p (ZMod (p^2))) = 0 := by
  let Y := poly p (ZMod (p^2))
  have hodd := hp.out.mod_two_eq_one_iff_ne_two.mpr (show p ≠ 2 by omega)
  have hθ : θ (invariant Y) = 0 := by rw [θ_invariant, show op Y=0 from op_poly p hp2, mul_zero]
  have hn : p/2+p/2+1=p := by omega
  have hsq : (p : ZMod (p^2))^2=0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hbound := inv_bound Y (p/2) (poly_degree p)
  change invariant Y = 0
  ext k
  rw [coeff_zero]
  rcases k with _ | k
  · have hc : Y.coeff 0 = p := by simp [Y, coeff_poly, c]
    have hz : Y.eval 0 = p := by rwa [← coeff_zero_eq_eval_zero]
    rw [coeff_zero_eq_eval_zero]
    simp [invariant, inv₀, θ, hz, hsq]
  · rcases lt_trichotomy (k+1) p with hlt | heq | hgt
    · have h := congrArg (fun F : (ZMod (p^2))[X] => F.coeff (k+1)) hθ
      rw [coeff_θ, coeff_zero] at h
      apply (small_cast_unit_prime_sq p (k+1) (by omega) hlt).mul_left_cancel
      simpa using h
    · rw [invariant, coeff_sub, coeff_X_mul, coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt hbound.1 (by omega)), show k = p/2+p/2 by omega,
          inv₁_top Y _ (poly_degree p)]
      have hmid : 2*((p/2 : ℕ) : ZMod (p^2))+1 = (p : ZMod (p^2)) := by
        simpa using congrArg (fun z : ℕ => (z : ZMod (p^2))) (show 2*(p/2)+1 = p by omega)
      rw [hmid, hsq]; ring
    · rw [invariant, coeff_sub, coeff_X_mul, coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt hbound.1 (by omega)), coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt hbound.2 (by omega)), sub_zero]

end A179524Reduction

end

/-! A degree-bounded polynomial solution of a regular third-order equation is determined by its first three derivatives at a point. -/
noncomputable section
open Polynomial Finset
namespace A179524Reduction

private theorem first_nonzero_jet {K : Type*} [Field K] (t : K) (g f : K[X]) (n : ℕ)
    (h : ∀ k < n, (derivative^[k] f).eval t = 0) :
    (derivative^[n] (g*f)).eval t = g.eval t * (derivative^[n] f).eval t := by
  rw [iterate_derivative_mul, eval_finsetSum, Finset.sum_eq_single_of_mem n (by simp)]
  · simp
  · intro k hk hkn
    have hlt : k < n := by simp only [mem_range] at hk; omega
    simp [nsmul_eq_mul, h k hlt]

theorem third_order_unique {K : Type*} [Field K] (t : K) (Y g A B C₀ : K[X])
    (hg : g.eval t ≠ 0)
    (hODE : g*(derivative^[3] Y) = A*(derivative^[2] Y) + B*Y.derivative + C₀*Y)
    (hjet : ∀ i < 3, (derivative^[i] Y).eval t = 0)
    (hf : (Y.natDegree.factorial : K) ≠ 0) : Y = 0 := by
  have vanish (n : ℕ) : (derivative^[n] Y).eval t = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hs : n < 3
      · exact hjet n hs
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
      have hh := congrArg (fun F : K[X] => (derivative^[k] F).eval t) hODE
      simp only [iterate_map_add, eval_add] at hh
      have hprod (P : K[X]) (l : ℕ) (hl : l ≤ 3) :
          (derivative^[k] (P * derivative^[l] Y)).eval t =
            P.eval t * (derivative^[k+l] Y).eval t := by
        rw [first_nonzero_jet, Function.iterate_add_apply]
        intro i hi
        rw [← Function.iterate_add_apply]
        exact ih (i+l) (by omega)
      change (derivative^[k] (g*derivative^[3] Y)).eval t =
          (derivative^[k] (A*derivative^[2] Y)).eval t +
          (derivative^[k] (B*derivative^[1] Y)).eval t + (derivative^[k] (C₀*derivative^[0] Y)).eval t at hh
      rw [hprod g 3 (by decide), hprod A 2 (by decide), hprod B 1 (by decide),
        hprod C₀ 0 (by decide), ih (k+2) (by omega), ih (k+1) (by omega),
        ih (k+0) (by omega)] at hh
      simpa [hg, Nat.add_comm k 3] using hh
  let n := Y.natDegree
  have hconst : (derivative^[n] Y).natDegree = 0 := by
    have := natDegree_iterate_derivative Y n
    simpa [n] using this
  have h := vanish n
  rw [eq_C_of_natDegree_eq_zero hconst, eval_C, coeff_iterate_derivative] at h
  simp only [zero_add, nsmul_eq_mul, Nat.descFactorial_self] at h
  apply leadingCoeff_eq_zero.mp
  exact (mul_eq_zero.mp h).resolve_left hf

theorem differential_unique {K : Type*} [Field K] (t : K) (Y : K[X])
    (ht : t ≠ 0) (ht1 : t ≠ 1) (h16 : (16:K) ≠ 0)
    (hODE : op Y = 0) (hY : Y.eval t = 0) (h₁ : (θ Y).eval t = 0)
    (h₂ : (θ (θ Y)).eval t = 0) (hf : (Y.natDegree.factorial : K) ≠ 0) : Y = 0 := by
  let g : K[X] := 16*(1-X)*X^3
  let A : K[X] := -48*X^2+72*X^3
  let B : K[X] := -15*X+52*X^2
  let C₀ : K[X] := 2*X
  apply third_order_unique t Y g A B C₀ _ _ _ hf
  · dsimp [g]
    simp [ht, ht1, sub_ne_zero.mpr ht1.symm, h16]
  · change g*Y.derivative.derivative.derivative =
      A*Y.derivative.derivative + B*Y.derivative + C₀*Y
    dsimp [g,A,B,C₀]
    simp only [op, core₀, core₁, θ, derivative_mul, derivative_add, derivative_X, one_mul] at hODE
    linear_combination hODE
  · have hd₁ : Y.derivative.eval t=0 := by simpa [θ, ht] using h₁
    have hd₂ : Y.derivative.derivative.eval t=0 := by
      simpa [θ, derivative_mul, ht, hd₁] using h₂
    intro k hk
    interval_cases k <;> assumption

end A179524Reduction

end

/-! Every root of the transformed polynomial away from 0 and 1 lifts modulo the prime square. -/
noncomputable section
open Polynomial Finset
namespace A179524Reduction

def red (p : ℕ) : ZMod (p^2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide)) _

lemma red_zero_square {p : ℕ} [hp : Fact p.Prime] (x : ZMod (p^2)) (hx : red p x = 0) :
    x^2 = 0 := by
  rw [← ZMod.natCast_zmod_val x] at hx ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hx
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow_of_dvd hx _

lemma unit_of_red_ne {p : ℕ} [hp : Fact p.Prime] (x : ZMod (p^2)) (hx : red p x ≠ 0) :
    IsUnit x := by
  rw [← ZMod.natCast_zmod_val x] at hx ⊢
  rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff] at hx
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by decide)).mpr hx

lemma red_zero_product {p : ℕ} [hp : Fact p.Prime] (x y : ZMod (p^2))
    (hx : red p x = 0) (hy : red p y = 0) : x*y = 0 := by
  rw [← ZMod.natCast_zmod_val x] at hx ⊢
  rw [← ZMod.natCast_zmod_val y] at hy ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hx hy
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  simpa only [sq] using Nat.mul_dvd_mul hx hy

lemma poly_mod_ne_zero (p : ℕ) [hp : Fact p.Prime] (hp2 : 2<p) :
    poly p (ZMod p) ≠ 0 := by
  have hodd := hp.out.mod_two_eq_one_iff_ne_two.mpr (show p ≠ 2 by omega)
  have hm : 2*(p/2)=p-1 := by omega
  have hb := negative_binomial_zmod p 0 (p/2) (by omega) (by omega)
  simp only [Nat.sub_zero, Nat.zero_add, Nat.choose_self, Nat.cast_one, mul_one] at hb
  intro hz
  have h := congrArg (fun F : (ZMod p)[X] => F.coeff (p/2)) hz
  rw [coeff_poly, if_pos le_rfl, c, show p+2*(p/2)=4*(p/2)+1 by omega,
    Nat.choose_self, mul_one, Nat.cast_pow, hm, hb, coeff_zero] at h
  exact (pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) h

lemma map_θ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (Y : R[X]) :
    (θ Y).map f = θ (Y.map f) := by simp [θ, derivative_map]

theorem root_lift (p : ℕ) [hp : Fact p.Prime] (hp2 : 2 < p) (t : ZMod (p^2))
    (ht : red p t ≠ 0) (ht1 : red p t ≠ 1) (hy : red p ((poly p (ZMod (p^2))).eval t) = 0) :
    (poly p (ZMod (p^2))).eval t = 0 := by
  let Y := poly p (ZMod (p^2))
  let y := Y.eval t
  let v := (θ Y).eval t
  let w := (θ (θ Y)).eval t
  have hI := congrArg (fun F : (ZMod (p^2))[X] => F.eval t) (invariant_poly p hp2)
  change (invariant Y).eval t = _ at hI
  simp only [invariant, inv₀, inv₁, eval_sub, eval_mul, eval_pow, eval_X, eval_zero,
    eval_add, eval_ofNat] at hI
  change 32*y*w-16*v^2-y^2-t*(32*y*w-16*v^2+16*y*v+4*y^2) = 0 at hI
  change red p y = 0 at hy
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
  have h16 : (16 : ZMod p) ≠ 0 := by convert pow_ne_zero 4 h2 using 1; norm_num
  have hv : red p v = 0 := by
    have h := congrArg (red p) hI
    simp only [map_mul, map_sub, map_pow, map_ofNat, map_add, map_zero, hy, mul_zero,
      zero_mul, zero_sub, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    have h' : (16 : ZMod p)*(red p t-1)*(red p v)^2 = 0 := by linear_combination h
    exact (sq_eq_zero_iff.mp ((mul_eq_zero.mp h').resolve_left
      (mul_ne_zero h16 (sub_ne_zero.mpr ht1))))
  have hm : Y.map (red p) = poly p (ZMod p) := by
    ext k
    simp only [Y, coeff_map, coeff_poly]
    split <;> simp
  have hw : red p w ≠ 0 := by
    intro hw
    have hop := congrArg (Polynomial.map (red p)) (op_poly p hp2)
    change (op Y).map (red p) = _ at hop
    simp only [op, core₀, core₁, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      map_θ, Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_zero] at hop
    have hd := (poly_degree (R := ZMod p) p).trans_lt (show p/2 < p by omega)
    have hf : ((poly p (ZMod p)).natDegree.factorial : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]; omega
    apply poly_mod_ne_zero p hp2
    apply differential_unique (red p t) _ ht ht1 h16
    · simpa only [hm, op, core₀, core₁] using hop
    · simpa only [← hm, eval_map_apply] using hy
    · simpa only [← hm, ← map_θ, eval_map_apply] using hv
    · simpa only [← hm, ← map_θ, eval_map_apply] using hw
    · exact hf
  rw [red_zero_square y hy, red_zero_square v hv] at hI
  have hyw : y*v=0 := red_zero_product y v hy hv
  have hcoef : red p (32*(1-t)*w) ≠ 0 := by
    have h32 : (32 : ZMod p) ≠ 0 := by convert pow_ne_zero 5 h2 using 1; norm_num
    simpa only [map_mul, map_ofNat, map_sub, map_one] using
      mul_ne_zero (mul_ne_zero h32 (sub_ne_zero.mpr ht1.symm)) hw
  apply (unit_of_red_ne _ hcoef).mul_left_cancel
  change 32*(1-t)*w*y = 32*(1-t)*w*0
  linear_combination hI + 16*t*hyw

theorem eval_neg_four (p : ℕ) :
    (poly p (ZMod (p^2))).eval (-4) = (transformed p : ZMod (p^2)) := by
  simp only [poly, transformed, eval_finsetSum, eval_monomial, Int.cast_sum, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast, c, Nat.cast_mul, Nat.cast_pow]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end A179524Reduction

end

/-! Extraction of the Hasse coefficient after a rational substitution fixing zero. -/
noncomputable section
open Polynomial Finset
namespace A179524Reduction

variable {K : Type*} [Field K]

def homSub (A B F : K[X]) (d : ℕ) : K[X] :=
  MvPolynomial.aeval ![A,B] (F.homogenize d)

lemma homSub_sum (A B F : K[X]) (d : ℕ) :
    homSub A B F d = ∑ i ∈ range (d+1), C (F.coeff i)*A^i*B^(d-i) := by
  simp [homSub, homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc,
    C_eq_algebraMap]

lemma homSub_pow (A B F : K[X]) (d n : ℕ) (h : F.natDegree ≤ d) :
    homSub A B (F^n) (d*n) = (homSub A B F d)^n := by
  induction n with
  | zero => simp [homSub]
  | succ n ih =>
    have hdeg := (natDegree_pow_le (p := F) (n := n)).trans (Nat.mul_le_mul_left n h)
    rw [pow_succ F, Nat.mul_succ, homSub, homogenize_mul _ _ (by simpa [Nat.mul_comm] using hdeg) h,
      map_mul, ← homSub, ← homSub, ih, pow_succ]

def wr (A B : K[X]) := A.derivative*B - A*B.derivative

private lemma exact_monomial (p : ℕ) [CharP K p] (A B : K[X]) (i d : ℕ) (hd : d+2 = 2*p)
    (hi : i ≤ d) :
    derivative (A^(i+1)*B^(d-i+1)) = C (i+1:K) * (A^i*B^(d-i)*wr A B) := by
  have hh : ((i+1:ℕ):K) + ((d-i+1:ℕ):K) = 0 := by
    rw [← Nat.cast_add, show i+1+(d-i+1)=2*p by omega, Nat.cast_mul, CharP.cast_eq_zero K p, mul_zero]
  have he : C ((d-i+1:ℕ):K) = -C ((i+1:ℕ):K) := by
    rw [← map_neg]
    exact congrArg C (eq_neg_of_add_eq_zero_right hh)
  rw [derivative_mul, derivative_pow_succ, derivative_pow_succ, pow_succ A i, pow_succ B (d-i)]
  simp only [Nat.cast_succ] at he
  rw [he, wr]
  ring

lemma transported_coeff (p : ℕ) [hp : Fact p.Prime] [CharP K p] (A₁ B F : K[X])
    (d : ℕ) (hd : d+2=2*p) :
    (homSub (X*A₁) B F d * wr (X*A₁) B).coeff (p-1) =
      F.coeff (p-1) * ((wr (X*A₁) B).eval 0)^p := by
  have hpos := hp.out.pos
  have hp1 : p-1 ∈ range (d+1) := by simp only [mem_range]; omega
  rw [homSub_sum, Finset.sum_mul, finsetSum_coeff, Finset.sum_eq_single_of_mem (p-1) hp1]
  · have hd' : d-(p-1)=p-1 := by omega
    rw [hd', mul_pow]
    have he (c : K) (T : K[X]) : C c*(X^(p-1)*A₁^(p-1))*B^(p-1)*T =
        X^(p-1)*(C c*(A₁*B)^(p-1)*T) := by rw [mul_pow]; ring
    rw [he, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
    simp only [eval_mul, eval_C, eval_pow, wr, derivative_mul, derivative_X, eval_sub, eval_X,
      eval_add, one_mul, zero_mul, add_zero, sub_zero]
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hpos]
  · intro i hi hne
    rw [show C (F.coeff i)*(X*A₁)^i*B^(d-i)*wr (X*A₁) B =
        C (F.coeff i)*((X*A₁)^i*B^(d-i)*wr (X*A₁) B) by ring, coeff_C_mul]
    apply mul_eq_zero_of_right
    have hle : i ≤ d := by simpa using hi
    have hunit : (i+1:K) ≠ 0 := by
      have hnd : ¬ p ∣ i+1 := by
        rintro ⟨j,hj⟩
        rcases j with _ | _ | j
        · simp at hj
        · simp at hj; omega
        · have hh : p*2 ≤ p*(j+1+1) := Nat.mul_le_mul_left p (by omega)
          omega
      simpa only [← Nat.cast_succ, Ne, CharP.cast_eq_zero_iff K p] using hnd
    apply (mul_eq_zero.mp ?_).resolve_left hunit
    have h := congrArg (fun U : K[X] => U.coeff (p-1)) (exact_monomial p (X*A₁) B i d hd hle)
    rw [coeff_derivative, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos, CharP.cast_eq_zero K p,
      mul_zero, coeff_C_mul] at h
    exact h.symm

lemma coeff_mul_pth (p : ℕ) [hp : Fact p.Prime] [CharP K p] (F T : K[X]) :
    (F*T^p).coeff (p-1) = F.coeff (p-1) * (T.eval 0)^p := by
  have hpos := hp.out.pos
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single_of_mem (p-1) (by simp)]
  · rw [Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]
  · intro i hi hne
    apply mul_eq_zero_of_right
    have hlt : p-1-i < p := by omega
    have hpos' : 0 < p-1-i := by simp only [mem_range] at hi; omega
    rw [← map_frobenius_expand, coeff_map, coeff_expand hpos, if_neg (by
      intro h; have := Nat.le_of_dvd hpos' h; omega), map_zero]

theorem hasse_vanish_of_transport (p : ℕ) [hp : Fact p.Prime] [CharP K p] (n : ℕ)
    (hn : 2*n+1=p) (A₁ B F : K[X]) (mu : K)
    (hf : F.natDegree ≤ 4)
    (hcert : F*(wr (X*A₁) B)^2 = C mu * homSub (X*A₁) B F 4)
    (ht : (wr (X*A₁) B).eval 0 ≠ 0) (hmu : mu^n ≠ 1) :
    (F^n).coeff (p-1) = 0 := by
  let T := wr (X*A₁) B
  have he : F^n*T^p = C (mu^n) * (homSub (X*A₁) B (F^n) (4*n)*T) := by
    rw [← hn, pow_succ, pow_mul T, ← mul_assoc, ← mul_pow, show F*T^2 = _ from hcert,
      mul_pow, map_pow, homSub_pow _ _ _ _ _ hf]
    ring
  have eq := congrArg (fun U : K[X] => U.coeff (p-1)) he
  rw [coeff_mul_pth, coeff_C_mul, transported_coeff p _ _ _ _ (by omega)] at eq
  have hz : (1-mu^n)*((F^n).coeff (p-1))*(T.eval 0)^p = 0 := by
    dsimp only [T] at *
    linear_combination eq
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ ht))).resolve_left
    (sub_ne_zero.mpr hmu.symm)

end A179524Reduction

end

/-! A fixed degree-five substitution for the cubic. The map is Babanskyy's (35)--(37),
conjugated by x ↦ 3x+2 and with common factors removed. Only the differential identity is used. -/
noncomputable section
open Polynomial Finset
namespace A179524Reduction

variable {K : Type*} [Field K]

def cubic (b : K) : K[X] := C 4*X^3 + C 8*X^2 + C b*X

def numer (s : K) : K[X] :=
  (-45+20*C s) + (-140+60*C s)*X + (-160+56*C s)*X^2 +
    (-80+16*C s)*X^3 - 16*X^4

def denom (s : K) : K[X] :=
  (9-4*C s) + (60-28*C s)*X + (160-56*C s)*X^2 +
    (80-80*C s)*X^3 + 80*X^4

lemma hom_cubic (b : K) (A B : K[X]) :
    homSub A B (cubic b) 4 = C 4*A^3*B + C 8*A^2*B^2 + C b*A*B^3 := by
  simp [homSub, cubic, homogenize_C_mul, homogenize_X_pow, homogenize_X, mul_assoc]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
lemma cubic_certificate (s : K) (hs : s^2=5) :
    cubic (2-s) * (wr (X*numer s) (denom s))^2 =
      C (-5 : K) * homSub (X*numer s) (denom s) (cubic (2-s)) 4 := by
  have h : (C s)^2=(5 : K[X]) := by rw [← map_pow, hs, C_ofNat]
  have h3 : (C s)^3=(5 : K[X])*C s := by rw [pow_succ, h]
  have h4 : (C s)^4=(25 : K[X]) := by rw [show 4=2*2 by decide, pow_mul, h]; norm_num
  have h5 : (C s)^5=(25 : K[X])*C s := by rw [pow_succ, h4]
  rw [hom_cubic, cubic, wr]
  simp only [numer, denom, derivative_add, derivative_sub, derivative_mul, derivative_pow,
    derivative_X, derivative_C, derivative_ofNat, map_sub, map_neg, C_ofNat, Nat.cast_ofNat]
  ring_nf
  simp only [h,h3,h4,h5]
  ring

theorem cubic_hasse_zero (p : ℕ) [hp : Fact p.Prime] [CharP K p] (n : ℕ)
    (hn : 2*n+1=p) (s : K) (hs : s^2=5) (h5 : (5:K) ≠ 0) (hm : (-5:K)^n ≠ 1) :
    (cubic (2-s)^n).coeff (p-1)=0 := by
  apply hasse_vanish_of_transport p n hn (numer s) (denom s) _ (-5)
  · unfold cubic; compute_degree <;> decide
  · exact cubic_certificate s hs
  · have hu : (9-4*s)*(9+4*s) = 1 := by linear_combination -16*hs
    have hh : (9-4*s) ≠ 0 := by intro h; simp [h] at hu
    have he : (wr (X*numer s) (denom s)).eval 0 = (-5)*(9-4*s)^2 := by
      simp [wr, numer, denom, derivative_mul]; ring
    rw [he]
    exact mul_ne_zero (neg_ne_zero.mpr h5) (pow_ne_zero _ hh)
  · exact hm

end A179524Reduction

end

/-! The central coefficient of the translated cubic satisfies the Gauss differential equation. -/
noncomputable section
open Polynomial Finset
namespace A179524Reduction

def hcoef (n k : ℕ) := n.choose k * (n-k).choose k * 2^(n-2*k)

def gauss (n : ℕ) (K : Type*) [CommRing K] : K[X] :=
  ∑ k ∈ range (n/2+1), monomial k (hcoef n k : K)

lemma coeff_gauss {K : Type*} [CommRing K] (n k : ℕ) :
    (gauss n K).coeff k = if k ≤ n/2 then (hcoef n k : K) else 0 := by
  classical
  simp [gauss, coeff_monomial]

lemma gauss_degree {K : Type*} [CommRing K] (n : ℕ) : (gauss n K).natDegree ≤ n/2 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by simp [coeff_gauss, Nat.not_le.mpr hk]

lemma central_quadratic {K : Type*} [Field K] (v : K) (n : ℕ) :
    ((C v+X*(X+C 2))^n).coeff n = (gauss n K).eval v := by
  rw [add_pow, finsetSum_coeff, gauss, eval_finsetSum]
  have ht (k : ℕ) (hk : k ∈ range (n+1)) :
      ((C v)^k * (X*(X+C 2))^(n-k) * (n.choose k : K[X])).coeff n =
        (hcoef n k : K)*v^k := by
    have hle : k ≤ n := by simpa using hk
    have hd : n-k ≤ n := Nat.sub_le .. 
    rw [mul_pow, ← map_pow, ← C_eq_natCast]
    have he (a b : K) (U : K[X]) : C a*(X^(n-k)*U)*C b = C (a*b)*(X^(n-k)*U) := by
      rw [map_mul]; ring
    rw [he, coeff_C_mul, coeff_X_pow_mul', if_pos hd, show n-(n-k)=k by omega, coeff_X_add_C_pow]
    simp only [hcoef, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show n-k-k=n-2*k by omega]
    ring
  rw [Finset.sum_congr rfl ht]
  simp only [eval_monomial]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hk hk'
  have hlt : n-k < k := by simp only [mem_range] at hk hk'; omega
  simp [hcoef, Nat.choose_eq_zero_of_lt hlt]

lemma cubic_gauss {K : Type*} [Field K] (v : K) (n : ℕ) :
    (cubic (4*v)^n).coeff (2*n) = 4^n*(gauss n K).eval v := by
  have h : cubic (4*v) = C 4*X*(C v+X*(X+C 2)) := by
    simp only [cubic, map_mul, C_ofNat]; ring
  rw [h, mul_pow, mul_pow, ← map_pow, mul_assoc, coeff_C_mul, two_mul, coeff_X_pow_mul,
    central_quadratic]

lemma hcoef_step (n k : ℕ) (hk : 2*(k+1) ≤ n) :
    4*(k+1)^2*hcoef n (k+1) = (n-2*k)*(n-2*k-1)*hcoef n k := by
  let u := n-k-1
  have hu : u+1=n-k := by dsimp [u]; omega
  have h1 := Nat.choose_succ_right_eq n k
  have h2 := Nat.choose_succ_right_eq u k
  have h3 := Nat.choose_mul_succ_eq u k
  rw [hu] at h3
  rw [show u-k = n-2*k-1 by dsimp [u]; omega] at h2
  rw [show n-k-k = n-2*k by omega] at h3
  have hp : 2^(n-2*k) = 4*2^(n-2*(k+1)) := by
    rw [show n-2*k = 2+(n-2*(k+1)) by omega, pow_add]; rfl
  simp only [hcoef, show n-(k+1)=u by dsimp [u]; omega, hp]
  calc
    _ = 4 * ((n.choose (k+1)*(k+1)) * (u.choose (k+1)*(k+1))) * 2^(n-2*(k+1)) := by ring
    _ = 4 * (n.choose k * (u.choose k*(n-k))) * (n-2*k-1) * 2^(n-2*(k+1)) := by rw [h1,h2]; ring
    _ = _ := by rw [h3]; ring

variable {K : Type*} [Field K]

def gaussOp (H : K[X]) := 16*(X*(1-X))*H.derivative.derivative +
  16*(1-2*X)*H.derivative - 3*H

lemma gauss_ode (p n : ℕ) [CharP K p] (hn : 2*n+1=p) :
    gaussOp (gauss n K) = 0 := by
  let H := gauss n K
  have hmid : 2*(n:K)+1=0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, CharP.cast_eq_zero K p]
      using congrArg (fun z : ℕ => (z : K)) hn
  have hrec (k : ℕ) : 16*((k:K)+1)^2*H.coeff (k+1) = (4*k+1)*(4*k+3)*H.coeff k := by
    simp only [H, coeff_gauss]
    by_cases hk : k+1 ≤ n/2
    · rw [if_pos hk, if_pos (by omega)]
      have h := congrArg (fun z : ℕ => (z : K)) (hcoef_step n k (by omega))
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
        Nat.cast_sub (show 2*k ≤ n by omega), Nat.cast_sub (show 1 ≤ n-2*k by omega)] at h
      linear_combination 4*h + (2*(n:K)-8*k-3)*((hcoef n k : ℕ):K)*hmid
    · rw [if_neg hk, mul_zero]
      by_cases h : k=n/2
      · rw [if_pos h.le]
        have hc : 2*k=n ∨ 2*k+1=n := by omega
        rcases hc with hh|hh
        · have he := congrArg (fun z : ℕ => (z : K)) hh
          push_cast at he
          have hz : 4*(k:K)+1=0 := by linear_combination 2*he + hmid
          rw [hz]; ring
        · have he := congrArg (fun z : ℕ => (z : K)) hh
          push_cast at he
          have hz : 4*(k:K)+3=0 := by linear_combination 2*he + hmid
          rw [hz]; ring
      · rw [if_neg (by omega), mul_zero]
  have e : 16*θ (θ H) - X*(16*θ (θ H)+16*θ H+3*H) = 0 := by
    ext k
    rcases k with _|k
    · simp [← C_ofNat, coeff_C_mul, coeff_θ]
    · simp only [coeff_sub, ← C_ofNat, coeff_C_mul, coeff_zero, coeff_X_mul, coeff_add,
        coeff_θ, Nat.cast_succ]
      linear_combination hrec k
  apply (mul_right_injective₀ (X_ne_zero (R := K)))
  change X*gaussOp H = X*0
  simp only [θ, derivative_mul, derivative_X, one_mul] at e
  unfold gaussOp
  linear_combination e

end A179524Reduction

end

/-! The reversed row satisfies a third order hypergeometric equation in characteristic p. -/
noncomputable section
open Polynomial Finset
namespace A179524Reduction

variable {K : Type*} [Field K]

def revRow (p : ℕ) (K : Type*) [CommRing K] : K[X] :=
  ∑ i ∈ range (p/2+1), monomial i (c p (p/2-i) : K)

lemma coeff_revRow (p k : ℕ) :
    (revRow p K).coeff k = if k ≤ p/2 then (c p (p/2-k) : K) else 0 := by
  classical
  simp [revRow, coeff_monomial]

lemma rev_degree (p : ℕ) : (revRow p K).natDegree ≤ p/2 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by simp [coeff_revRow, Nat.not_le.mpr hk]

theorem rev_eval (p : ℕ) (t : K) (ht : t ≠ 0) :
    (poly p K).eval t = t^(p/2)*(revRow p K).eval t⁻¹ := by
  simp only [poly, revRow, eval_finsetSum, eval_monomial, Finset.mul_sum]
  conv_lhs => rw [← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ p/2 := by simpa using hi
  conv_rhs => lhs; rw [← Nat.sub_add_cancel h, pow_add]
  rw [inv_pow]
  field_simp

def hyperOp (V : K[X]) :=
  32*X^2*(1-X)*V.derivative.derivative.derivative +
  (96*X-144*X^2)*V.derivative.derivative + (32-102*X)*V.derivative - 3*V

theorem hyper_ode (p : ℕ) [hp : Fact p.Prime] [CharP K p] (h₂ : 2 < p) :
    hyperOp (revRow p K) = 0 := by
  let n := p/2
  let V := revRow p K
  have ho := hp.out.mod_two_eq_one_iff_ne_two.mpr (show p ≠ 2 by omega)
  have hmid : 2*(n:K)+1=0 := by
    have h : 2*n+1=p := by dsimp [n]; omega
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, CharP.cast_eq_zero K p]
      using congrArg (fun z : ℕ => (z : K)) h
  have hrec (k : ℕ) :
      32*((k:K)+1)^3*V.coeff (k+1) = (4*k+1)*(2*k+1)*(4*k+3)*V.coeff k := by
    simp only [V, coeff_revRow]; change 32*((k:K)+1)^3*(if k+1 ≤ n then (c p (n-(k+1)):K) else 0) =
        _ * (if k ≤ n then (c p (n-k):K) else 0)
    by_cases hk : k+1 ≤ n
    · rw [if_pos hk, if_pos (by omega)]
      let m := n-(k+1)
      have hm : m+1=n-k := by dsimp [m]; omega
      have hm' : m+1+k=n := by dsimp [m]; omega
      have hm2 : 2*(m+1)<p := by dsimp [m,n] at *; omega
      let f : ZMod (p^2) →+* K := ZMod.castHom (m := p) (dvd_pow_self p (by decide)) K
      have h := congrArg f (recurrence p m hm2)
      simp only [map_mul, map_natCast, map_pow, map_sub, map_add, map_one, map_ofNat, hm] at h
      have hmk := congrArg (fun z : ℕ => (z : K)) hm'
      push_cast at hmk
      have e : 2*((m:K)+1) = -(2*k+1) := by linear_combination 2*hmk + hmid
      have e₁ : 4*((m:K)+1)-1= -(4*k+3) := by linear_combination 2*e
      have e₂ : 4*((m:K)+1)+1= -(4*k+1) := by linear_combination 2*e
      have e₃ : 2*((m:K)+1)-1= -(2*((k:K)+1)) := by linear_combination e
      rw [e₁,e₂,e₃] at h
      change 32*((k:K)+1)^3*(c p m : K) = _
      linear_combination 2*h - ((4*(k:K)+1)*(4*k+3)*(c p (n-k) : K))*e
    · rw [if_neg hk, mul_zero]
      by_cases hh : k=n
      · rw [hh, if_pos le_rfl, hmid]; ring
      · rw [if_neg (by omega), mul_zero]
  have e : 32*θ (θ (θ V)) - X*(32*θ (θ (θ V))+48*θ (θ V)+22*θ V+3*V) = 0 := by
    ext k
    rcases k with _|k
    · simp [← C_ofNat, coeff_C_mul, coeff_θ]
    · simp only [coeff_sub, ← C_ofNat, coeff_C_mul, coeff_zero, coeff_X_mul, coeff_add,
        coeff_θ, Nat.cast_succ]
      linear_combination hrec k
  apply (mul_right_injective₀ (X_ne_zero (R := K)))
  change X*hyperOp V = X*0
  simp only [θ, derivative_mul, derivative_add, derivative_X, one_mul] at e
  unfold hyperOp
  linear_combination e

end A179524Reduction

end

/-! Polynomial change of variable and the symmetric-square equation, all in characteristic p. -/
noncomputable section
open Polynomial Finset
namespace A179524Reduction

variable {K : Type*} [Field K]

def symOp (W : K[X]) :=
  16*(X*(1-X))^2*W.derivative.derivative.derivative +
  48*(X*(1-X))*(1-2*X)*W.derivative.derivative +
  (16*(1-2*X)^2-44*(X*(1-X)))*W.derivative - 6*(1-2*X)*W

def argPoly : K[X] := 4*X*(1-X)

lemma sym_of_gauss (H : K[X]) (hh : gaussOp H=0) : symOp (H^2) = 0 := by
  have hd := congrArg derivative hh
  simp only [gaussOp, derivative_zero, derivative_add, derivative_sub, derivative_mul, derivative_X,
    derivative_ofNat, derivative_one, zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero] at hd
  unfold gaussOp at hh
  simp only [symOp, sq, derivative_mul, derivative_add]
  linear_combination 2*(X*(1-X))*H*hd + 6*(X*(1-X))*H.derivative*hh + 2*(1-2*X)*H*hh

lemma sym_of_hyper (V : K[X]) (hv : hyperOp V=0) : symOp (V.comp argPoly) = 0 := by
  have h := congrArg (fun F : K[X] => F.comp argPoly) hv
  simp only [hyperOp, sub_comp, add_comp, mul_comp, pow_comp, X_comp, ofNat_comp, one_comp,
    zero_comp, argPoly] at h
  simp only [symOp, argPoly, derivative_comp, derivative_add, derivative_sub, derivative_mul,
    derivative_X, derivative_ofNat, derivative_one, derivative_zero, zero_mul, one_mul,
    mul_zero, mul_one, zero_add, add_zero, zero_sub, derivative_neg]
  linear_combination 2*(1-2*X)*h

lemma sym_linear (a b : K) (U V : K[X]) :
    symOp (C a*U-C b*V) = C a*symOp U-C b*symOp V := by
  simp only [symOp, derivative_sub, derivative_C_mul]; ring

private lemma sym_euler (W : K[X]) :
    X*symOp W = 16*θ (θ (θ W)) - X*(32*θ (θ (θ W))+48*θ (θ W)+28*θ W+6*W) +
      X*(X*(16*θ (θ (θ W))+48*θ (θ W)+44*θ W+12*W)) := by
  simp only [symOp, θ, derivative_add, derivative_mul, derivative_X, one_mul]
  ring

lemma sym_unique (p : ℕ) [hp : Fact p.Prime] [CharP K p] (W : K[X]) (h16 : (16:K) ≠ 0)
    (hdeg : W.natDegree < p) (hw : symOp W=0) (h₀ : W.coeff 0=0) : W=0 := by
  have h := sym_euler W
  rw [hw, mul_zero] at h
  ext k
  rw [coeff_zero]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : p ≤ k
    · exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_le hk)
    cases k with
    | zero => exact h₀
    | succ k =>
      have eqn := congrArg (fun U : K[X] => U.coeff (k+1)) h
      simp only [coeff_add, coeff_sub, coeff_X_mul, coeff_zero, ← C_ofNat, coeff_C_mul, coeff_θ,
        ih k (by omega), mul_zero, add_zero, sub_zero] at eqn
      have hz : (((X : K[X])*(16*θ (θ (θ W))+48*θ (θ W)+44*θ W+12*W)).coeff k)=0 := by
        rcases k with _|k
        · simp
        · simp only [coeff_X_mul, coeff_add, ← C_ofNat, coeff_C_mul, coeff_θ, ih k (by omega),
            mul_zero, add_zero]
      simp only [C_ofNat] at eqn
      rw [hz, add_zero] at eqn
      have hnon : ((k+1:ℕ):K) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff K p]; intro hh
        exact hk (Nat.le_of_dvd (by omega) hh)
      simpa only [mul_eq_zero, h16, hnon, false_or] using eqn.symm

theorem gauss_rev_identity (p : ℕ) [hp : Fact p.Prime] [CharP K p] (hp2 : 2 < p) :
    let H := gauss (p/2) K
    let V := revRow p K
    C (H.eval 0)^2*(V.comp argPoly) = C (V.eval 0)*H^2 := by
  let n := p/2
  let H := gauss n K
  let V := revRow p K
  have ho := hp.out.mod_two_eq_one_iff_ne_two.mpr (show p ≠ 2 by omega)
  have hn : 2*n+1=p := by dsimp [n]; omega
  have h2 : (2:K) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun hh => (not_le.mpr hp2) (Nat.le_of_dvd (by decide) hh)
    simpa only [← CharP.cast_eq_zero_iff K p, Nat.cast_ofNat] using h
  have h16 : (16:K) ≠ 0 := by convert pow_ne_zero 4 h2 using 1; norm_num
  change C (H.eval 0)^2*V.comp argPoly = C (V.eval 0)*H^2
  rw [← map_pow, ← sub_eq_zero]
  apply sym_unique p _ h16
  · have hh : H.natDegree ≤ n/2 := gauss_degree n
    have hv : V.natDegree ≤ n := rev_degree p
    have ha : (argPoly (K:=K)).natDegree ≤ 2 := by unfold argPoly; compute_degree
    have hcv := (natDegree_comp_le (p := V) (q := argPoly)).trans (Nat.mul_le_mul hv ha)
    have hsq := (natDegree_pow_le (p := H) (n := 2)).trans (Nat.mul_le_mul_left 2 hh)
    apply lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt _ _)
    · have := (natDegree_C_mul_le ((H.eval 0)^2) (V.comp argPoly)).trans hcv; omega
    · have := (natDegree_C_mul_le (V.eval 0) (H^2)).trans hsq; omega
  · rw [sym_linear, sym_of_gauss H (gauss_ode p n hn), sym_of_hyper V (hyper_ode p hp2)]
    ring
  · rw [coeff_zero_eq_eval_zero]
    simp [argPoly, eval_comp]; ring

end A179524Reduction

end

section
/-! The four residue classes are inert for the discriminant -20. -/
namespace A179524Reduction

def inert (p : ℕ) : Prop := p%20=11 ∨ p%20=13 ∨ p%20=17 ∨ p%20=19

lemma arithmetic_inert (p : ℕ) [hp : Fact p.Prime] (hh : inert p) :
    (-5 : ZMod p)^(p/2) = -1 := by
  have h5p : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp2 : p ≠ 2 := by unfold inert at hh; omega
  have qr := legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (q:=p) (by decide) hp2
  have hs : legendreSym p (-5) = -1 := by
    rw [show (-5 : ℤ) = -(5:ℕ) by norm_num, legendreSym.at_neg hp2, qr, legendreSym.mod]
    simp only [Nat.cast_ofNat]
    rcases hh with h|h|h|h
    · rw [ZMod.χ₄_nat_three_mod_four (by omega), show (p:ℤ)%5=1 by omega]
      norm_num
    · rw [ZMod.χ₄_nat_one_mod_four (by omega), show (p:ℤ)%5=3 by omega]
      norm_num
    · rw [ZMod.χ₄_nat_one_mod_four (by omega), show (p:ℤ)%5=2 by omega]
      norm_num
    · rw [ZMod.χ₄_nat_three_mod_four (by omega), show (p:ℤ)%5=4 by omega]
      norm_num
  have h := legendreSym.eq_pow p (-5)
  simpa only [hs, Int.cast_neg, Int.cast_one, Int.cast_ofNat] using h.symm

end A179524Reduction

end

/-! Combining the coefficient identities, the nonsquare condition and the prime-square lift. -/
noncomputable section
open Polynomial Finset
namespace A179524Reduction

lemma map_poly_eval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ) (t : R) :
    f ((poly p R).eval t) = (poly p S).eval (f t) := by
  simp [poly, eval_finsetSum, eval_monomial, map_sum]

lemma inert_root (p : ℕ) [hp : Fact p.Prime] (hh : inert p) :
    (poly p (ZMod p)).eval (-4) = 0 := by
  let n := p/2
  have hp5 : 5 < p := by unfold inert at hh; omega
  have hp2 : 2 < p := by omega
  have ho := hp.out.mod_two_eq_one_iff_ne_two.mpr (show p ≠ 2 by omega)
  have hn : 2*n+1=p := by dsimp [n]; omega
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  have hu (i : ℕ) (hi : 0 < i) (hip : i < p) : (i:K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]; intro h
    exact (not_le.mpr hip) (Nat.le_of_dvd hi h)
  have h2 : (2:K) ≠ 0 := by simpa using hu 2 (by decide) hp2
  have h4 : (4:K) ≠ 0 := by simpa using hu 4 (by decide) (by omega)
  have h5 : (5:K) ≠ 0 := by simpa using hu 5 (by decide) hp5
  have hm : (-5:K)^n ≠ 1 := by
    have h := congrArg f (arithmetic_inert p hh)
    simp only [map_pow, map_neg, map_one, map_ofNat] at h
    intro he
    have hs : (-1:K) = 1 := h.symm.trans he
    apply h2
    linear_combination -hs
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (5:K) (n:=2) (by decide)
  let v := (2-s)/4
  have hv : 4*v=2-s := by dsimp [v]; rw [mul_comm, div_mul_cancel₀ _ h4]
  have hz : (argPoly (K:=K)).eval v = (-4:K)⁻¹ := by
    apply (mul_right_injective₀ (neg_ne_zero.mpr h4))
    change (-4:K)*argPoly.eval v = (-4:K)*(-4:K)⁻¹
    rw [mul_inv_cancel₀ (neg_ne_zero.mpr h4)]
    simp only [argPoly, eval_mul, eval_ofNat, eval_X, eval_sub, eval_one]
    calc
      _ = (4*v-2)^2-4 := by ring
      _ = 1 := by rw [hv]; linear_combination hs
  have hH : (gauss n K).eval v=0 := by
    have h := cubic_hasse_zero p n hn s hs h5 hm
    rw [← hv, show p-1=2*n by omega, cubic_gauss] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ h4)
  have hc : (gauss n K).eval 0 = 2^n := by
    simp [← coeff_zero_eq_eval_zero, coeff_gauss, hcoef]
  have eqn := congrArg (fun F : K[X] => F.eval v) (gauss_rev_identity (K:=K) p hp2)
  change (C ((gauss n K).eval 0)^2*(revRow p K).comp argPoly).eval v =
      (C ((revRow p K).eval 0)*(gauss n K)^2).eval v at eqn
  simp only [eval_mul, eval_pow, eval_C, eval_comp, hH, hz, hc, zero_pow (by decide : 2≠0),
    mul_zero] at eqn
  have hV := (mul_eq_zero.mp eqn).resolve_left (pow_ne_zero _ (pow_ne_zero _ h2))
  have htarget := rev_eval p (-4:K) (neg_ne_zero.mpr h4)
  rw [hV, mul_zero] at htarget
  apply f.injective
  rwa [map_zero, map_poly_eval, map_neg, map_ofNat]

theorem prime_square_sum (p : ℕ) [hp : Fact p.Prime] (hh : inert p) :
    (∑ k ∈ range p, OeisA179524.a k) ≡ 0 [ZMOD (p:ℤ)^2] := by
  have hp5 : 5 < p := by unfold inert at hh; omega
  have hp2 : 2 < p := by omega
  have h4 : (4 : ZMod p) ≠ 0 := by
    have h : ¬p ∣ 4 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 4) hd; omega
    simpa using (ZMod.natCast_eq_zero_iff 4 p).not.mpr h
  have h5 : (5 : ZMod p) ≠ 0 := by
    have h : ¬p ∣ 5 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 5) hd; omega
    simpa using (ZMod.natCast_eq_zero_iff 5 p).not.mpr h
  have ht : red p (-4) ≠ 0 := by simpa only [map_neg, map_ofNat, neg_ne_zero] using h4
  have ht1 : red p (-4) ≠ 1 := by
    simp only [map_neg, map_ofNat]
    intro he
    apply h5
    linear_combination -he
  have hroot := root_lift p hp2 (-4) ht ht1 (by simpa only [map_poly_eval, map_neg, map_ofNat] using inert_root p hh)
  apply (sum_transform p hp2).trans
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero, ← eval_neg_four]
  exact hroot

end A179524Reduction

open OeisA179524

theorem soak_solution (p : ℕ) (hp : p.Prime)
    (h_mod : (p : ℤ) ≡ 11 [ZMOD 20] ∨ (p : ℤ) ≡ 13 [ZMOD 20] ∨
      (p : ℤ) ≡ 17 [ZMOD 20] ∨ (p : ℤ) ≡ 19 [ZMOD 20]) :
    ∑ k ∈ Finset.range p, a k ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
  let : Fact p.Prime := ⟨hp⟩
  apply A179524Reduction.prime_square_sum
  simp only [Int.ModEq] at h_mod
  unfold A179524Reduction.inert
  omega

end
