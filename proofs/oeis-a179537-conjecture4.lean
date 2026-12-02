-- OeisA179537.conjecture4: proof of the statement in google-deepmind/formal-conjectures
-- at revision 2a315101d438a68c0ebdf22b7485ac731624efed.
-- Statement: https://github.com/google-deepmind/formal-conjectures/blob/2a315101d438a68c0ebdf22b7485ac731624efed/FormalConjectures/OEIS/179537.lean
-- Written by gpt-6.2-astra running unattended, 2026-11-26. Checked by the Lean kernel
-- against that exact statement, standard axioms only. Reviews: https://glimmerindex.com/proofs/oeis-a179537-conjecture4

import FormalConjectures.OEIS.«179537»
import Mathlib

/-!
# The weighted congruence for OEIS A179537

The alternating sums of binomial squares at even and odd indices give a
central-binomial cube sum and a quadratic-character sum. The common even-index
recurrence and the reciprocity calculation are taken from the lane's checked
proof of OeisA179537.conjecture2. The cube evaluation uses Kasper Andersen's
finite identity, Lemma 4.1 of Z.-W. Sun, *Super congruences and Euler numbers*
(https://arxiv.org/abs/1001.4453). All the identities used are proved below.
-/

open Finset
open OeisA179537

lemma choose_product (n k : ℕ) : n.choose k * (n-k).choose k =
    n.choose (2*k) * (2*k).choose k := by
  simpa [show 2*k-k=k by omega] using
    (Nat.choose_mul (n := n) (show k ≤ 2*k by omega)).symm

lemma a_rewrite (n : ℕ) : a n =
    ∑ k ∈ range (n+1), (n.choose (2*k) : ℤ)^2 * ((2*k).choose k : ℤ)^2 * (-16 : ℤ)^k := by
  unfold a
  apply sum_congr rfl
  intro k hk
  have hh : (n.choose k : ℤ) * ((n-k).choose k : ℤ) =
      (n.choose (2*k) : ℤ) * ((2*k).choose k : ℤ) := by
    exact_mod_cast choose_product n k
  calc
    _ = ((n.choose k : ℤ) * ((n-k).choose k : ℤ))^2 * (-16 : ℤ)^k := by ring
    _ = _ := by rw [hh]; ring

namespace BinomialSquares

def T (m p : ℕ) : ℤ := ∑ n ∈ range p, (-1 : ℤ)^n * (n.choose m : ℤ)^2

def Q (m n : ℤ) : ℤ := -2*n^2+(6*m+8)*n-(5*m+8)*(m+1)

def B (m n : ℕ) : ℤ := (n.choose (m+1) : ℤ)^2 * Q m n

lemma choose_step (n m : ℕ) :
    (n.choose (m+1) : ℤ)*((m : ℤ)+1) = (n.choose m : ℤ)*((n : ℤ)-m) := by
  by_cases h : m ≤ n
  · have hh := Nat.choose_succ_right_eq n m
    exact_mod_cast hh
  · have hh : n < m := by omega
    rw [Nat.choose_eq_zero_of_lt hh, Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma step (m n : ℕ) :
    -B m (n+1)-B m n =
      4*((m : ℤ)+2)^2*(n.choose (m+2) : ℤ)^2 +
        ((m : ℤ)+1)*((m : ℤ)+2)*(n.choose m : ℤ)^2 := by
  have h₁ := choose_step n m
  have h₂ := congrArg (fun z : ℤ => z^2) (choose_step n (m+1))
  have hpascal : ((n+1).choose (m+1) : ℤ) = (n.choose m : ℤ)+(n.choose (m+1) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ n m
  unfold B Q
  rw [hpascal]
  push_cast at *
  linear_combination 2*(2*(n.choose m : ℤ)*m-(n.choose m : ℤ)*n+2*(n.choose m : ℤ)+
      3*(n.choose (m+1) : ℤ)*m-2*(n.choose (m+1) : ℤ)*n+3*(n.choose (m+1) : ℤ))*h₁ - 4*h₂

lemma recurrence (m p : ℕ) :
    4*((m : ℤ)+2)^2*T (m+2) p + ((m : ℤ)+1)*((m : ℤ)+2)*T m p =
      (-1 : ℤ)^p*B m p := by
  induction p with
  | zero => simp [T, B]
  | succ p ih =>
    have hw := step m p
    simp only [T, sum_range_succ] at ih ⊢
    rw [pow_succ]
    linear_combination ih - (-1 : ℤ)^p*hw

lemma base_case {p : ℕ} (hp : Odd p) : T 0 p = 1 := by
  have hh := geom_sum_mul (-1 : ℤ) p
  rw [hp.neg_one_pow] at hh
  simp only [T, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one]
  linarith

lemma boundary_vanishes {p m : ℕ} (hp : p.Prime) (hm : m+1 < p) :
    B m p ≡ 0 [ZMOD (p : ℤ)^2] := by
  have hdiv := hp.dvd_choose_self (show m+1 ≠ 0 by omega) hm
  obtain ⟨t, ht⟩ := hdiv
  unfold B
  rw [ht]
  apply Int.modEq_zero_iff_dvd.mpr
  refine ⟨(t : ℤ)^2 * Q m p, ?_⟩
  push_cast
  ring

lemma recurrence_mod {p m : ℕ} (hp : p.Prime) (hm : m+1 < p) :
    4*((m : ℤ)+2)^2*T (m+2) p + ((m : ℤ)+1)*((m : ℤ)+2)*T m p ≡
      0 [ZMOD (p : ℤ)^2] := by
  rw [recurrence]
  simpa using (boundary_vanishes hp hm).mul_left ((-1 : ℤ)^p)

lemma cancel_coprime {p c : ℕ} (hp : 0 < p) (hc : Nat.Coprime p c)
    {a b : ℤ} (hh : (c : ℤ)*a ≡ (c : ℤ)*b [ZMOD (p : ℤ)]) :
    a ≡ b [ZMOD (p : ℤ)] := by
  have hgcd : Int.gcd (p : ℤ) (c : ℤ) = 1 := by
    simpa only [Int.gcd_natCast_natCast] using hc
  have h' := hh.cancel_left_div_gcd (show (0 : ℤ) < p by exact_mod_cast hp)
  simpa [hgcd] using h'

lemma inner_sum {p : ℕ} (hp : p.Prime) (hodd : Odd p) (k : ℕ) (hk : 2*k < p) :
    (-16 : ℤ)^k * T (2*k) p ≡ ((2*k).choose k : ℤ) [ZMOD (p : ℤ)^2] := by
  induction k with
  | zero => simp [base_case hodd]
  | succ k ih =>
    have hk0 : 2*k < p := by omega
    have hrec := (recurrence_mod hp (show 2*k+1 < p by omega)).mul_left ((-16 : ℤ)^k)
    have hih := (ih hk0).mul_left (2*((k : ℤ)+1)*(2*(k : ℤ)+1))
    have hcentral : ((k : ℤ)+1)*((2*(k+1)).choose (k+1) : ℤ) =
        2*(2*(k : ℤ)+1)*((2*k).choose k : ℤ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hs : ((k : ℤ)+1)^2 * ((-16 : ℤ)^(k+1)*T (2*(k+1)) p) ≡
        ((k : ℤ)+1)^2 * ((2*(k+1)).choose (k+1) : ℤ) [ZMOD (p : ℤ)^2] := by
      have hh := hih.sub hrec
      convert hh using 1
      · rw [pow_succ]
        push_cast
        rw [show 2*k+2=2*(k+1) by omega]
        ring
      · linear_combination ((k : ℤ)+1)*hcentral
    have hc : Nat.Coprime (p^2) ((k+1)^2) :=
      (Nat.coprime_of_lt_prime (by omega) (by omega) hp).pow 2 2
    apply cancel_coprime (p := p^2) (c := (k+1)^2) (pow_pos hp.pos _) hc
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hs

end BinomialSquares



open Finset
namespace Weighted179537

def cb (k : ℕ) : ℤ := ((2*k).choose k : ℕ)

lemma cb_step (k : ℕ) :
    ((k : ℤ)+1)*cb (k+1) = 2*(2*(k : ℤ)+1)*cb k := by
  unfold cb
  exact_mod_cast Nat.succ_mul_centralBinom_succ k

def row (n k : ℕ) : ℤ := ((n+k-1).choose k : ℕ)

lemma row_right {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((k : ℤ)+1)*row n (k+1) = (n+k:ℤ)*row n k := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hh := Nat.add_one_mul_choose_eq (a+k) k
  unfold row
  simp only [Nat.succ_eq_add_one]
  rw [show a+1+(k+1)-1 = (a+k)+1 by omega, show a+1+k-1=a+k by omega]
  push_cast
  exact_mod_cast (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.mul_comm] using hh.symm :
    (k+1)*((a+k)+1).choose (k+1) = ((a+1)+k)*(a+k).choose k)

lemma row_down {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (n:ℤ)*row (n+1) k = (n+k:ℤ)*row n k := by
  have hh := Nat.choose_mul_succ_eq (n+k-1) k
  rw [show n+k-1+1=n+k by omega, show n+k-k=n by omega] at hh
  unfold row
  rw [show n+1+k-1=n+k by omega]
  exact_mod_cast (by simpa [Nat.mul_comm] using hh.symm :
    n * (n+k).choose k = (n+k)*(n+k-1).choose k)

/-- Integer certificate for the difference of consecutive rows in Andersen’s sum. -/
def cert (n k : ℕ) : ℤ := (2*(k:ℤ)+3*n)*((k:ℤ)*row n k)^2

lemma cert_diff {n : ℕ} (hn : 0 < n) (k : ℕ) :
    cert n (k+1)-cert n k =
      (n:ℤ)^2 * ((4*n+2:ℤ)*row (n+1) k^2 - n*row n k^2) := by
  unfold cert
  push_cast
  rw [row_right hn, show (n:ℤ)^2*((4*n+2:ℤ)*row (n+1) k^2-n*row n k^2) =
    (4*n+2:ℤ)*((n:ℤ)*row (n+1) k)^2-(n:ℤ)^3*row n k^2 by ring, row_down hn]
  ring

def rowsum (n : ℕ) : ℤ := ∑ k ∈ range n, row n k ^ 2

lemma rowsum_rec {n : ℕ} (hn : 0 < n) :
    4*((4*n+2:ℤ)*rowsum (n+1) - n*rowsum n) = (21*n+8:ℤ)*cb n^2 := by
  have ht : ∀ j : ℕ, cert n j = (n:ℤ)^2 *
      ((4*n+2:ℤ)*(∑ k ∈ range j, row (n+1) k ^ 2) -
          n*(∑ k ∈ range j, row n k ^ 2)) := by
    intro j
    induction j with
    | zero => simp [cert]
    | succ j ih =>
      simp only [sum_range_succ]
      linear_combination ih + cert_diff hn j
  have hEnd : row (n+1) n = cb n := by
    unfold row cb
    rw [show n+1+n-1=2*n by omega]
  have hhalf := row_down hn n
  rw [hEnd] at hhalf
  have npos : 0 < (n:ℤ) := by exact_mod_cast hn
  have he : cb n = 2*row n n := by nlinarith only [hhalf, npos, mul_eq_zero.mp (show (n:ℤ)*(cb n-2*row n n)=0 by linear_combination hhalf)]
  have htel := ht n
  simp only [cert] at htel
  unfold rowsum
  rw [sum_range_succ, hEnd]
  apply mul_left_cancel₀ (show (n:ℤ)^2 ≠ 0 by positivity)
  rw [he]
  linear_combination -4*htel

lemma andersen (n : ℕ) :
    ∑ k ∈ range n, (21*k+8:ℤ)*cb k^3 = 4*n*cb n*rowsum n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n=0
    · subst n; decide
    have hr := rowsum_rec (Nat.pos_of_ne_zero hn)
    have hc := cb_step n
    rw [sum_range_succ, ih]
    push_cast
    linear_combination -(cb n)*hr - 4*rowsum (n+1)*hc

lemma mul_prime_lift {a b : ℤ} {p : ℕ} (h : a ≡ b [ZMOD (p:ℤ)]) :
    (p:ℤ)*a ≡ p*b [ZMOD (p:ℤ)^2] := by
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h
  apply Int.modEq_iff_dvd.mpr
  exact ⟨z, by linear_combination (p:ℤ)*hz⟩

lemma weight_cubes (p : ℕ) [Fact p.Prime] :
    (∑ k ∈ range p, (21*k+8:ℤ)*cb k^3) ≡ 8*p [ZMOD (p:ℤ)^2] := by
  have hp : p.Prime := Fact.out
  have hc : cb p ≡ 2 [ZMOD (p:ℤ)] := by
    simpa [cb, Nat.mul_comm, Nat.choose_one_right] using
      (Choose.choose_mul_mul_modEq_choose (p:=p) (a:=2) (b:=1))
  have hr : rowsum p ≡ 1 [ZMOD (p:ℤ)] := by
    have hpos := hp.pos
    obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    unfold rowsum
    have h0 : row p 0 = 1 := by simp [row]
    have hs : (∑ k ∈ range q, row p (k+1)^2) ≡ 0 [ZMOD (p:ℤ)] := by
      apply Int.modEq_zero_iff_dvd.mpr
      apply dvd_sum
      intro k hk
      have hk' := mem_range.mp hk
      have hh := Choose.choose_modEq_choose_mod_mul_choose_div (n:=p+k) (k:=k+1) (p:=p)
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (show k < p by omega),
        Nat.mod_eq_of_lt (show k+1<p by omega), Nat.choose_succ_self, Nat.cast_zero, zero_mul] at hh
      have he : row p (k+1) ≡ 0 [ZMOD (p:ℤ)] := by
        simpa [row, show p+(k+1)-1=p+k by omega] using hh
      exact dvd_pow (Int.modEq_zero_iff_dvd.mp he) (by decide : 2 ≠ 0)
    calc
      _ = (∑ k ∈ range q, row p (k+1)^2) + row p 0 ^ 2 := by
        conv_lhs => rw [show range p = range (q+1) by rw [hq]]
        exact Finset.sum_range_succ' _ _
      _ ≡ _ [ZMOD (p:ℤ)] := by simpa [h0] using hs.add_right (1:ℤ)
  rw [andersen]
  convert mul_prime_lift ((hc.mul hr).mul_left 4) using 1 <;> ring

end Weighted179537

/-! The finite binomial expansion and its quadratic character. -/
open Finset
namespace Weighted179537

lemma inert_character {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-7) =
      (letI : Fact (Nat.Prime 7) := ⟨by decide⟩; legendreSym 7 p) := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ho := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp2
  have hm : p%4=1 ∨ p%4=3 := by omega
  rw [legendreSym.at_neg hp2, ZMod.χ₄_eq_neg_one_pow ho]
  rcases hm with hm | hm
  · rw [ZMod.neg_one_pow_div_two_of_one_mod_four hm, one_mul]
    exact (legendreSym.quadratic_reciprocity_one_mod_four hm (by decide)).symm
  · rw [ZMod.neg_one_pow_div_two_of_three_mod_four hm, neg_one_mul]
    exact (legendreSym.quadratic_reciprocity_three_mod_four hm (by decide)).symm


lemma small_nonzero {a p : ℕ} (h : 0<a) (hlt : a<p) : (a:ZMod p) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt h hlt)

lemma cb_mod_half {p d : ℕ} [Fact p.Prime] (hd : p=2*d+1) (k : ℕ) (hk : k≤d) :
    (cb k : ZMod p) = (-4:ZMod p)^k * d.choose k := by
  have hp : p.Prime := Fact.out
  have hz : (2*(d:ZMod p)+1) = 0 := by
    norm_cast
    rw [← hd]
    exact ZMod.natCast_self p
  induction k with
  | zero => simp [cb]
  | succ k ih =>
    have hkn : (k+1:ℕ)<p := by omega
    have hunit : (k+1:ZMod p) ≠ 0 := by
      exact_mod_cast (small_nonzero (by omega) hkn : ((k+1:ℕ):ZMod p)≠0)
    have hCB := congrArg (Int.castRingHom (ZMod p)) (cb_step k)
    have hrow := congrArg (Int.castRingHom (ZMod p)) (BinomialSquares.choose_step d k)
    simp at hCB hrow
    apply mul_left_cancel₀ hunit
    rw [pow_succ]
    linear_combination hCB + (2*(2*(k:ZMod p)+1))*(ih (by omega)) +
      4*(-4:ZMod p)^k*hrow + 2*(-4:ZMod p)^k*(d.choose k)*hz

lemma end_cb {p d : ℕ} [Fact p.Prime] (hd : p = 2*d+1) (hp2 : p ≠ 2) :
    (-16:ℤ)^d * cb d ≡ (16:ℤ)^d [ZMOD (p:ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [cb_mod_half hd d le_rfl, Nat.choose_self, Nat.cast_one, mul_one, ← mul_pow]
  have hp : p.Prime := Fact.out
  have h2 : (2:ZMod p) ≠ 0 := by
    exact_mod_cast (small_nonzero (by decide) (by have := hp.two_le; omega) :
      ((2:ℕ):ZMod p) ≠ 0)
  have h4 : (4:ZMod p)^d = 1 := by
    rw [show (4:ZMod p) = 2^2 by norm_num, ← pow_mul, show 2*d=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h2
  rw [show (-16:ZMod p)*(-4)=16*4 by ring, mul_pow, h4, mul_one]

lemma character_sum {p d : ℕ} [Fact p.Prime] (hd : p=2*d+1) (hp2 : p≠2) (hp3 : p≠3) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∑ k ∈ range (d+1), (16:ℤ)^k * cb k) ≡ legendreSym 7 p [ZMOD (p:ℤ)] := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp : p.Prime := Fact.out
  have hp_gt : 3 < p := by have := hp.two_le; omega
  have h3 : ((3:ℤ):ZMod p) ≠ 0 := by
    exact_mod_cast (small_nonzero (by decide) hp_gt : ((3:ℕ):ZMod p)≠0)
  have hsym : legendreSym p (-63) = legendreSym 7 p := by
    rw [show (-63:ℤ)=(-7)*3^2 by decide, legendreSym.mul, legendreSym.sq_one' p h3,
      mul_one, inert_character hp2]
  change _ ≡ legendreSym 7 p [ZMOD (p:ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff, ← hsym, legendreSym.eq_pow, show p/2=d by omega]
  push_cast
  calc
    _ = ∑ k ∈ range (d+1), (-64:ZMod p)^k * 1^(d-k) * d.choose k := by
      apply sum_congr rfl
      intro k hk
      rw [cb_mod_half hd k (by simpa using hk), one_pow, mul_one, ← mul_assoc, ← mul_pow]
      norm_num
    _ = _ := by rw [← add_pow]; norm_num

end Weighted179537

/-! Alternating moments of squared binomial coefficients. -/
open Finset BinomialSquares
namespace Weighted179537

def W (m p : ℕ) : ℤ := ∑ n ∈ range p, (42*n+37:ℤ)*(-1:ℤ)^n*(n.choose m:ℤ)^2

lemma weighted_step (m n : ℕ) :
    (2*n+1-m:ℤ)*(n.choose m:ℤ)^2 = (m+1:ℤ)*
      (((n+1).choose (m+1):ℤ)^2 - (n.choose (m+1):ℤ)^2) := by
  rw [Nat.choose_succ_succ']
  push_cast
  linear_combination -2*(n.choose m:ℤ)*(choose_step n m)

lemma moment (m p : ℕ) : W m p =
    (21*m+16:ℤ)*T m p - 42*(m+1:ℤ)*T (m+1) p -
      21*(m+1:ℤ)*(-1:ℤ)^p*(p.choose (m+1):ℤ)^2 := by
  induction p with
  | zero => simp [W,T]
  | succ p ih =>
    simp only [W,T,sum_range_succ] at ih ⊢
    rw [pow_succ]
    linear_combination ih + 21*(-1:ℤ)^p * weighted_step m p

lemma T_one (d : ℕ) : T 1 (2*d+1) = d*(2*d+1:ℤ) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show 2*(d+1)+1=(2*d+1)+1+1 by omega]
    simp only [T, sum_range_succ, Nat.choose_one_right] at ih ⊢
    have hodd : Odd (2*d+1) := ⟨d,rfl⟩
    rw [pow_succ (-1:ℤ) (2*d+1), hodd.neg_one_pow]
    push_cast at *
    linear_combination ih

lemma to_sq_eq {a b : ℤ} {p : ℕ} (h : a ≡ b [ZMOD (p:ℤ)^2]) :
    (a : ZMod (p^2)) = (b : ZMod (p^2)) :=
  (ZMod.intCast_eq_intCast_iff _ _ _).mpr (by simpa only [Nat.cast_pow] using h)

lemma of_sq_eq {a b : ℤ} {p : ℕ} (h : (a : ZMod (p^2)) = (b : ZMod (p^2))) :
    a ≡ b [ZMOD (p:ℤ)^2] := by
  simpa only [Nat.cast_pow] using (ZMod.intCast_eq_intCast_iff _ _ _).mp h

lemma odd_moment {p d : ℕ} (hp : p.Prime) (hd : p=2*d+1)
    (k : ℕ) (hk : 2*k+1 < p) :
    (-16:ℤ)^k * (2*k+1:ℤ) * cb k * (2*T (2*k+1) p) ≡ -p*(16:ℤ)^k [ZMOD (p:ℤ)^2] := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, one_mul, mul_one,
      cb, Nat.choose_zero_right, Nat.cast_one]
    rw [hd, T_one]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-1, ?_⟩
    push_cast
    ring
  | succ k ih =>
    have hprev := to_sq_eq (ih (by omega))
    have hrec := to_sq_eq (recurrence_mod hp (m:=2*k+1) (by omega))
    have hcb := congrArg (Int.castRingHom (ZMod (p^2))) (cb_step k)
    have hidx : 2*k+1+2 = 2*(k+1)+1 := by omega
    rw [hidx] at hrec
    push_cast at hprev hrec
    simp at hcb
    have hu0 := ZMod.isUnit_natCast_iff_not_dvd_pow (d:=2) (a:=2*k+3) hp (by decide)
    have hu : IsUnit (2*(k:ZMod (p^2))+3) := by
      convert hu0.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) using 1
      push_cast
      ring
    have hrec' : 4*(2*(k:ZMod (p^2))+3)*(T (2*(k+1)+1) p:ZMod (p^2)) +
        (2*k+2:ZMod (p^2))*(T (2*k+1) p:ZMod (p^2)) = 0 := by
      apply hu.mul_left_cancel
      linear_combination hrec
    apply of_sq_eq
    push_cast
    simp only [pow_succ (-16:ZMod (p^2)) k, pow_succ (16:ZMod (p^2)) k]
    linear_combination 16*hprev -
      8*(-16:ZMod (p^2))^k*(cb (k+1):ZMod (p^2))*hrec' +
      16*(-16:ZMod (p^2))^k*(T (2*k+1) p:ZMod (p^2))*hcb

end Weighted179537

/-! Reassemble the two binomial moments and handle the two small primes. -/
open Finset OeisA179537 BinomialSquares
namespace Weighted179537

lemma odd_corrected {p d : ℕ} [Fact p.Prime] (hd : p=2*d+1) (hp2 : p≠2)
    (k : ℕ) (hk : k ≤ d) :
    (-16:ℤ)^k * cb k * (-(2*k+1:ℤ) *
      (2*T (2*k+1) p + (-1:ℤ)^p*(p.choose (2*k+1):ℤ)^2)) ≡
        p * (16:ℤ)^k [ZMOD (p:ℤ)^2] := by
  have hp : p.Prime := Fact.out
  rcases lt_or_eq_of_le hk with hlt | rfl
  · obtain ⟨z,hz⟩ := hp.dvd_choose_self (show 2*k+1≠0 by omega) (show 2*k+1<p by omega)
    have hh := Int.modEq_iff_dvd.mp (odd_moment hp hd k (by omega))
    obtain ⟨u,hu⟩ := hh
    rw [hz]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-u + (-16:ℤ)^k * cb k * (2*k+1:ℤ)*(-1:ℤ)^p*z^2, ?_⟩
    push_cast
    linear_combination -hu
  · have hodd : Odd p := ⟨k,hd⟩
    have ht : T p p = 0 := by
      unfold T
      apply sum_eq_zero
      intro j hj
      simp [Nat.choose_eq_zero_of_lt (mem_range.mp hj)]
    have hcast : (2*k+1:ℤ) = p := by exact_mod_cast hd.symm
    rw [← hd, Nat.choose_self, ht, hodd.neg_one_pow, hcast]
    convert mul_prime_lift (end_cb hd hp2) using 1 <;> push_cast <;> ring

lemma summand {p d : ℕ} [Fact p.Prime] (hd : p=2*d+1) (hp2 : p ≠ 2)
    (k : ℕ) (hk : k ≤ d) :
    cb k ^ 2 * (-16:ℤ)^k * W (2*k) p ≡
      2 * ((21*k+8:ℤ)*cb k^3) + 21*p*((16:ℤ)^k*cb k) [ZMOD (p:ℤ)^2] := by
  have he := (inner_sum (Fact.out : p.Prime) (show Odd p from ⟨d,hd⟩) k (by omega)).mul_left
    ((42*k+16:ℤ)*cb k^2)
  have ho := (odd_corrected hd hp2 k hk).mul_left (21*cb k)
  rw [moment]
  convert he.add ho using 1 <;> unfold cb <;> push_cast <;> ring

lemma reorder (p : ℕ) :
    (∑ n ∈ range p, (42*n+37:ℤ)*(-1:ℤ)^n*a n) =
      ∑ k ∈ range p, cb k^2*(-16:ℤ)^k*W (2*k) p := by
  calc
    _ = ∑ n ∈ range p, ∑ k ∈ range p,
        ((42*n+37:ℤ)*(-1:ℤ)^n)*(n.choose (2*k):ℤ)^2*cb k^2*(-16:ℤ)^k := by
      apply sum_congr rfl
      intro n hn
      rw [a_rewrite, mul_sum]
      simp only [← mul_assoc, cb]
      apply sum_subset (by intro k hk; simp only [mem_range] at *; omega)
      intro k hk hkn
      have hlt : n < 2*k := by simp only [mem_range] at *; omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [W,mul_sum]
      apply sum_congr rfl
      intro n hn
      ring

lemma reduction {p d : ℕ} [Fact p.Prime] (hd : p=2*d+1) (hp2 : p ≠ 2) :
    (∑ n ∈ range p, (42*n+37:ℤ)*(-1:ℤ)^n*a n) ≡
      2*(∑ k ∈ range p, (21*k+8:ℤ)*cb k^3) +
      21*p*(∑ k ∈ range (d+1), (16:ℤ)^k*cb k) [ZMOD (p:ℤ)^2] := by
  rw [reorder]
  let cubes (k : ℕ) : ℤ := (21*k+8:ℤ)*cb k^3
  let term (k : ℕ) : ℤ := cb k^2*(-16:ℤ)^k*W (2*k) p
  have cutoff : d+1 ≤ p := by omega
  have hzero (k : ℕ) (hk : d+1≤k) : term k = 0 := by
    have hW : W (2*k) p = 0 := by
      unfold W
      apply sum_eq_zero
      intro j hj
      have hlt : j<2*k := by have := mem_range.mp hj; omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    simp [term,hW]
  have horig : ∑ k ∈ range p, term k = ∑ k ∈ range (d+1), term k :=
    (sum_subset (range_mono cutoff) (by
      intro k hk hnot
      exact hzero k (by simpa using hnot))).symm
  have hc : (∑ k ∈ range (d+1), cubes k) ≡ (∑ k ∈ range p, cubes k) [ZMOD (p:ℤ)^2] := by
    apply Int.modEq_iff_dvd.mpr
    rw [← sum_range_add_sum_Ico cubes cutoff]
    simp only [add_sub_cancel_left]
    apply dvd_sum
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    have hp : p.Prime := Fact.out
    have hh : p ∣ (2*k).choose k := by
      simpa [two_mul] using hp.dvd_choose_add hu hu (by omega)
    obtain ⟨z,hz⟩ := hh
    unfold cubes cb
    rw [hz]
    refine ⟨(21*k+8:ℤ)*p*z^3, ?_⟩
    push_cast
    ring
  change (∑ k ∈ range p, term k) ≡ _ [ZMOD (p:ℤ)^2]
  rw [horig]
  calc
    _ ≡ ∑ k ∈ range (d+1), (2*cubes k + 21*p*((16:ℤ)^k*cb k)) [ZMOD (p:ℤ)^2] :=
      Int.ModEq.sum fun k hk => summand hd hp2 k (by simpa using hk)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≡ _ [ZMOD (p:ℤ)^2] := (hc.mul_left 2).add_right _

theorem main_result {p d : ℕ} [Fact p.Prime] (hd : p=2*d+1) (hp2 : p≠2) (hp3 : p≠3) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∑ k ∈ range p, (42*k+37:ℤ)*(-1:ℤ)^k*a k) ≡
      p*(21*legendreSym 7 p+16) [ZMOD (p:ℤ)^2] := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply (reduction hd hp2).trans
  have h := ((weight_cubes p).mul_left 2).add ((mul_prime_lift (character_sum hd hp2 hp3)).mul_left 21)
  convert h using 1 <;> ring

end Weighted179537

theorem Weighted179537.all_primes (p : ℕ) [Fact p.Prime] :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∑ k ∈ Finset.range p, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k)) ≡
      (p : ℤ) * (21 * legendreSym 7 p + 16) [ZMOD (p : ℤ) ^ 2] := by
  by_cases h2 : p=2
  · subst p; decide
  by_cases h3 : p=3
  · subst p; decide
  obtain ⟨d,hd⟩ := (Fact.out : p.Prime).odd_of_ne_two h2
  exact Weighted179537.main_result hd h2 h3

-- Use the original primality certificate in the elaborated statement.
theorem soak_solution (p : ℕ) [Fact p.Prime] (_hp7 : p ≠ 7) :
    letI : Fact (Nat.Prime 7) := ⟨OeisA179537.conjecture1._proof_1⟩
    (∑ k ∈ Finset.range p, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k)) ≡
      (p : ℤ) * (21 * legendreSym 7 p + 16) [ZMOD (p : ℤ) ^ 2] :=
  Weighted179537.all_primes p
