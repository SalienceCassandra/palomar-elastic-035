module

public import Residue
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.List.Dedup
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Large mean and the discrepancy of an incomplete final period
-/

@[expose] public section

namespace ElasticMathematics.Coeff035
open ArithmeticFunction

def parts (d : ℕ) : Finset (ℕ × ℕ) :=
  d.divisorsAntidiagonal.filter (fun x => Squarefree x.1)

theorem unique_parts {a b c d : ℕ} (ha : Squarefree a) (hc : Squarefree c)
    (hb : b ≠ 0) (hd : d ≠ 0) (h : a*b^2 = c*d^2) : a = c ∧ b = d := by
  have pair (p : ℕ) : a.factorization p = c.factorization p ∧
      b.factorization p = d.factorization p := by
    have h' := congrArg (fun n : ℕ => n.factorization p) h
    simp only [Nat.factorization_mul ha.ne_zero (pow_ne_zero 2 hb),
      Nat.factorization_mul hc.ne_zero (pow_ne_zero 2 hd), Nat.factorization_pow,
      add_apply, smul_apply, smul_eq_mul] at h'
    have ha' := ha.natFactorization_le_one p
    have hc' := hc.natFactorization_le_one p
    omega
  exact ⟨Nat.eq_of_factorization_eq ha.ne_zero hc.ne_zero (fun p => (pair p).1),
         Nat.eq_of_factorization_eq hb hd (fun p => (pair p).2)⟩

theorem parts_bound (L : ℕ) :
    (∑ d ∈ L.divisors, (parts d).card) ≤ (L^2).divisors.card := by
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun u => u.2.1 * u.2.2 ^ 2)
  · rintro ⟨n, a, b⟩ h
    obtain ⟨hn, hx⟩ := Finset.mem_sigma.mp h
    obtain ⟨hL, hpos⟩ := Nat.mem_divisors.mp hn
    obtain ⟨hab, _⟩ := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hx).1
    change a*b=n at hab
    change a*b^2 ∈ (L^2).divisors
    apply Nat.mem_divisors.mpr
    refine ⟨dvd_trans ?_ (pow_dvd_pow_of_dvd hL 2), pow_ne_zero 2 hpos⟩
    rw [← hab]
    exact ⟨a, by ring⟩
  · rintro ⟨n, a, b⟩ h ⟨m, c, d⟩ k he
    obtain ⟨hx, ha⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp h).2
    obtain ⟨hy, hc⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp k).2
    obtain ⟨hn, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    obtain ⟨hm, hm0⟩ := Nat.mem_divisorsAntidiagonal.mp hy
    change a*b=n at hn
    change c*d=m at hm
    have hb : b ≠ 0 := by intro h0; apply hn0; rw [← hn, h0, mul_zero]
    have hd : d ≠ 0 := by intro h0; apply hm0; rw [← hm, h0, mul_zero]
    obtain ⟨rfl, rfl⟩ := unique_parts (a:=a) (c:=c) ha hc hb hd he
    rw [← hn, ← hm]

theorem natAbs_le_card {α : Type*} (s : Finset α) (f : α → ℤ)
    (h : ∀ x ∈ s, (f x).natAbs ≤ 1) : (∑ x ∈ s, f x).natAbs ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hu := ih (fun x hx => h _ (Finset.mem_insert_of_mem hx))
    have hv := h a (Finset.mem_insert_self ..)
    omega

def coeff (w : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ x ∈ n.divisorsAntidiagonal, moebius x.1 * ((w x.2 : ℤ) - 1)

theorem coeff_bound (w : ℕ → ℕ) (hb : ∀ n, w n ≤ 2) (n : ℕ) :
    (coeff w n).natAbs ≤ (parts n).card := by
  have eq : coeff w n = ∑ x ∈ parts n, moebius x.1 * ((w x.2 : ℤ) - 1) := by
    unfold coeff parts
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro x hx hn
    have hs : ¬Squarefree x.1 := fun h => hn (Finset.mem_filter.mpr ⟨hx,h⟩)
    rw [moebius_eq_zero_of_not_squarefree hs, zero_mul]
  rw [eq]
  apply natAbs_le_card
  intro x _
  have hh := hb x.2
  rcases moebius_eq_or x.1 with h|h|h <;> rw [h] <;> simp only [zero_mul, one_mul, neg_one_mul] <;> omega

theorem coeff_sum (w : ℕ → ℕ) (m : ℕ) (hm : 0 < m) :
    ∑ d ∈ m.divisors, coeff w d = (w m : ℤ) - 1 := by
  apply (sum_eq_iff_sum_mul_moebius_eq (f:=coeff w) (g:=fun n => (w n : ℤ) - 1)).mpr _ m hm
  intro n _
  simp only [Int.cast_id, coeff]

theorem exists_coeff (L : ℕ) (hp : 0<L) (w : ℕ→ℕ) (hb : ∀ n, w n ≤ 2) :
    ∃ b : ℕ → ℤ, (∀ m, m ∣ L → ∑ d ∈ m.divisors, b d = (w m : ℤ) - 1) ∧
      (∑ d ∈ L.divisors, (b d).natAbs) ≤ (L^2).divisors.card := by
  refine ⟨coeff w, fun m hm => coeff_sum w m (Nat.pos_of_dvd_of_pos hm hp), ?_⟩
  exact (Finset.sum_le_sum fun d _ => coeff_bound w hb d).trans (parts_bound L)

end ElasticMathematics.Coeff035

namespace ElasticMathematics.Discrepancy035
open scoped BigOperators

/-- The number of positive multiples of d at most N is floor(N/d). -/
theorem multiples (N d : ℕ) (c : ℤ) :
    (∑ i ∈ Finset.range N, if d ∣ i+1 then c else 0) = (N/d : ℕ) * c := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,Nat.succ_div]
    split_ifs <;> simp_all [add_mul]

/-- Expand a centered gcd weight in divisor pulses, before summing. -/
theorem expand (L n : ℕ) (hL : 0 < L) (w : ℕ → ℕ) (b : ℕ → ℤ)
    (hg : ∀ n, 0 < n → w n = w (n.gcd L))
    (he : ∀ m, m ∣ L → ∑ d ∈ m.divisors, b d = (w m : ℤ)-1)
    (hn : 0 < n) :
    (w n : ℤ) - 1 = ∑ d ∈ L.divisors, if d ∣ n then b d else 0 := by
  rw [hg n hn,← he _ (Nat.gcd_dvd_right n L),← Finset.sum_filter]
  congr 1
  ext d
  have hnL := (Nat.gcd_pos_of_pos_right n hL).ne'
  simp [Nat.mem_divisors,hL.ne',hnL,Nat.dvd_gcd_iff,and_comm]

theorem expand_sum (L N : ℕ) (hL : 0 < L) (w : ℕ → ℕ) (b : ℕ → ℤ)
    (hg : ∀ n, 0 < n → w n = w (n.gcd L))
    (he : ∀ m, m ∣ L → ∑ d ∈ m.divisors, b d = (w m : ℤ)-1) :
    ((∑ i ∈ Finset.range N, w (i+1) : ℕ) : ℤ) - N =
      ∑ d ∈ L.divisors, (N/d : ℕ) * b d := by
  calc
    _ = ∑ i ∈ Finset.range N, ((w (i+1) : ℤ)-1) := by
      simp [Finset.sum_sub_distrib]
    _ = ∑ i ∈ Finset.range N, ∑ d ∈ L.divisors, if d ∣ i+1 then b d else 0 := by
      exact Finset.sum_congr rfl (fun i _ => expand L (i+1) hL w b hg he (by omega))
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun d _ => multiples _ _ _)

/-- The scaled rounding error is between 0 and L. -/
theorem gap_bounds (N L d : ℕ) (hL : 0 < L) (hd : d ∣ L) :
    0 ≤ (N:ℤ) * (L/d : ℕ) - (L:ℤ) * (N/d : ℕ) ∧
      (N:ℤ) * (L/d : ℕ) - (L:ℤ) * (N/d : ℕ) ≤ (L:ℤ) := by
  have hpos := Nat.pos_of_dvd_of_pos hd hL
  have hL' : (d:ℤ) * (L/d : ℕ) = L := by exact_mod_cast Nat.mul_div_cancel' hd
  have hn : (N%d : ℕ) + (d:ℤ) * (N/d : ℕ) = N := by exact_mod_cast Nat.mod_add_div N d
  have hrem : ((N%d : ℕ) : ℤ) ≤ d := by exact_mod_cast (Nat.mod_lt N hpos).le
  have hrem' := mul_le_mul_of_nonneg_right hrem (show (0 : ℤ) ≤ (L/d : ℕ) by positivity)
  have he : (N:ℤ) * (L/d : ℕ) - (L:ℤ) * (N/d : ℕ) = ((N%d : ℕ) : ℤ) * (L/d : ℕ) := by
    linear_combination -(↑(L/d : ℕ):ℤ) * hn + (↑(N/d : ℕ):ℤ) * hL'
  rw [he]
  exact ⟨by positivity,hrem'.trans hL'.le⟩

/-- One centered rounding error contributes at most L times its absolute coefficient. -/
theorem one_bound (N L d : ℕ) (hL : 0 < L) (hd : d ∣ L) (c : ℤ) :
    2*(N:ℤ) * ((L/d : ℕ) * c) - 2*(L:ℤ) * ((N/d : ℕ) * c) ≤
      (L:ℤ) * ((c.natAbs:ℤ) + c) := by
  obtain ⟨h0,h1⟩ := gap_bounds N L d hL hd
  rw [Int.natCast_natAbs]
  rcases le_total 0 c with h|h
  · rw [abs_of_nonneg h]
    linarith only [mul_le_mul_of_nonneg_right h1 h]
  · rw [abs_of_nonpos h]
    linarith only [mul_nonpos_of_nonneg_of_nonpos h0 h]

theorem discrepancy_given_coeff (L N : ℕ) (hp : 0 < L) (w : ℕ→ℕ)
    (hg : ∀ n, 0 < n → w n=w (n.gcd L)) (b : ℕ → ℤ)
    (he : ∀ m, m ∣ L → ∑ d ∈ m.divisors, b d = (w m : ℤ)-1) :
    2*N*(∑ i ∈ Finset.range L, w (i+1)) + L ≤
      2*L*(∑ i ∈ Finset.range N, w (i+1)) + L*((∑ d ∈ L.divisors, (b d).natAbs) + w L) := by
  have hs := Finset.sum_le_sum (s := L.divisors)
    (fun d hd => one_bound N L d hp (Nat.dvd_of_mem_divisors hd) (b d))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, he L dvd_rfl, ← expand_sum L L hp w b hg he,
    ← expand_sum L N hp w b hg he, ← Nat.cast_sum] at hs
  zify
  push_cast at hs
  linarith only [hs]


/-- Retain the endpoint correction. In particular a vanishing endpoint saves two units
in the coefficient of L compared to the uniform estimate. -/
theorem discrepancy_sharp (L N : ℕ) (hp : 0<L) (w : ℕ→ℕ) (hb : ∀ n, w n ≤2)
    (hg : ∀ n, 0<n → w n=w (n.gcd L)) :
    2*N*(∑ i ∈ Finset.range L, w (i+1)) + L ≤
      2*L*(∑ i ∈ Finset.range N, w (i+1)) + L*((L^2).divisors.card+w L) := by
  obtain ⟨b,he,hb'⟩ := Coeff035.exists_coeff L hp w hb
  refine (discrepancy_given_coeff L N hp w hg b he).trans ?_
  exact Nat.add_le_add_left (Nat.mul_le_mul_left L (Nat.add_le_add_right hb' _)) _

/-- The uniform bound, independent of both prefix length and endpoint value. -/
theorem discrepancy (L N : ℕ) (hp : 0<L) (w : ℕ→ℕ) (hb : ∀ n, w n ≤2)
    (hg : ∀ n, 0<n → w n=w (n.gcd L)) :
    2*N*(∑ i ∈ Finset.range L, w (i+1)) ≤
      2*L*(∑ i ∈ Finset.range N, w (i+1)) + L*((L^2).divisors.card+1) := by
  have hs := discrepancy_sharp L N hp w hb hg
  have hh := Nat.mul_le_mul_left L (hb L)
  rw [Nat.mul_add] at hs ⊢
  omega

end ElasticMathematics.Discrepancy035

namespace ElasticMathematics.Factor035
open Edges035
open scoped BigOperators

/-- Once the factor two is included, the square-divisor count grows
no faster than the modulus under increasing any prime exponent. -/
theorem prime_ratio (p e j : ℕ) (hp : 2 ≤ p) (h2 : p = 2 → 0 < e) (h : e ≤ j) :
    (2*j+1) * p^e ≤ (2*e+1) * p^j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have hstep : 2*(j+1)+1 ≤ (2*j+1)*p := by
      by_cases h' : p = 2
      · have := h2 h'; subst p; omega
      · have h3 : 3 ≤ p := by omega
        exact le_trans (by omega) (Nat.mul_le_mul_left (2*j+1) h3)
    calc
      _ ≤ (2*j+1)*p * p^e := Nat.mul_le_mul_right _ hstep
      _ = (2*j+1)*p^e * p := by ring
      _ ≤ (2*e+1)*p^j * p := Nat.mul_le_mul_right _ ih
      _ = (2*e+1)*p^(j+1) := by rw [pow_succ,mul_assoc]

theorem three_estimate (b : ℕ) (hb : 2 ≤ b) :
    2*((4*b+3)*(2*b+1)*27+1) ≤ 3^b*385 := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ]
    have hb2 : 4 ≤ b*b := Nat.mul_le_mul hb hb
    nlinarith

theorem log_compare (x : ℕ) (hx : 0 < x) :
    Nat.log 2 x ≤ 2*Nat.log 3 x + 1 := by
  have hh : 2 ^ Nat.log 2 x < 2 ^ (2*(Nat.log 3 x+1)) := by
    rw [pow_mul]
    exact (lt_of_le_of_lt (Nat.pow_log_le_self 2 hx.ne')
      (Nat.lt_pow_succ_log_self (by decide : 1<3) x)).trans_le
      (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
  by_contra! h
  exact (not_le_of_gt hh) (Nat.pow_le_pow_right (by decide) (by omega))

private def smallExponent (B p : ℕ) : ℕ :=
  if p=2 then Nat.log 2 (4*B) else if p=3 then Nat.log 3 (4*B)
  else if p∈({5,7,11} : Finset ℕ) then 1 else 0

private theorem small_estimate (B : ℕ) (hB : 3≤B) :
    let S := ({2,3,5,7,11} : Finset ℕ)
    4*B*((∏ p ∈ S, (2 * smallExponent B p + 1)) + 1) ≤
      ∏ p ∈ S, p ^ smallExponent B p := by
  let a := Nat.log 2 (4*B)
  let b := Nat.log 3 (4*B)
  have hb : 2 ≤ b := Nat.le_log_of_pow_le (by decide : 1<3) (by norm_num; omega)
  have ha : a ≤ 2*b+1 := log_compare _ (by omega)
  have h2 : 4*B ≤ 2^a*2 := by
    rw [← pow_succ]
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
  have h3 : 2*((2*a+1)*(2*b+1)*27+1) ≤ 3^b*385 := by
    apply le_trans _ (three_estimate b hb)
    have hh : 2*a+1 ≤ 4*b+3 := by omega
    exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right
      (Nat.mul_le_mul_right 27 (Nat.mul_le_mul_right (2*b+1) hh)) 1)
  have hmain : 4*B*((2*a+1)*(2*b+1)*27+1) ≤ (2^a)*(3^b*385) := by
    apply le_trans (Nat.mul_le_mul_right _ h2)
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ h3
  dsimp only
  norm_num [smallExponent,Finset.prod_insert]
  unfold a b at hmain
  convert hmain using 1; ring

theorem square_divisors_eq (L : ℕ) (hL : 0 < L) :
    (L^2).divisors.card = ∏ p ∈ L.primeFactors, (2*L.factorization p+1) := by
  rw [Nat.card_divisors (pow_ne_zero 2 hL.ne'),Nat.primeFactors_pow _ (by decide : 2≠0)]
  simp only [Nat.factorization_pow,smul_apply,smul_eq_mul]

private theorem comparison (L c : ℕ) (hL : 0 < L) (u : ℕ → ℕ)
    (hu : ∀ p ∈ L.primeFactors, u p ≤ L.factorization p)
    (h2 : 0 < u 2)
    (hc : c * ((∏ p ∈ L.primeFactors, (2*u p+1)) + 1) ≤
      ∏ p ∈ L.primeFactors, p^u p) :
    c * ((L^2).divisors.card+1) ≤ L := by
  have hprod : (∏ p ∈ L.primeFactors, p^L.factorization p) = L := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors (n:=L) (fun p e => p^e)]
    exact Nat.prod_factorization_pow_eq_self hL.ne'
  have hpos : 0 < ∏ p ∈ L.primeFactors, p^u p := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hcmp : (L^2).divisors.card * (∏ p ∈ L.primeFactors, p^u p) ≤
      (∏ p ∈ L.primeFactors, (2*u p+1)) * L := by
    rw [square_divisors_eq L hL]
    conv_rhs => arg 2; rw [← hprod]
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro p hp
    exact prime_ratio _ _ _ (Nat.prime_of_mem_primeFactors hp).two_le
      (fun he => by subst p; exact h2) (hu p hp)
  apply Nat.le_of_mul_le_mul_right _ hpos
  have hh := Nat.mul_le_mul_right L hc
  rw [mul_assoc,add_mul,one_mul] at hh
  rw [mul_assoc,add_mul,one_mul]
  rw [mul_comm L]
  exact le_trans (Nat.mul_le_mul_left c (Nat.add_le_add hcmp (by
    apply le_trans _ hprod.le
    apply Finset.prod_le_prod
    intro p hp
    exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hu p hp)))) hh

theorem factor_bound (B : ℕ) (hB : 3 ≤ B) :
    let L := universalPeriod (2*B)
    4*B*((L^2).divisors.card + 1) ≤ L := by
  let L := universalPeriod (2*B)
  have hL : 0 < L := universalPeriod_pos _
  have hsub : ({2,3,5,7,11} : Finset ℕ) ⊆ L.primeFactors := by
    intro p hp
    have hsmall : 0<p ∧ p≤11 ∧ p.Prime := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
    exact Nat.mem_primeFactors.mpr ⟨hsmall.2.2,divides_universalPeriod _ _ hsmall.1
      (by omega),hL.ne'⟩
  apply comparison L (4*B) hL (smallExponent B)
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    apply (hpr.pow_dvd_iff_le_factorization hL.ne').mp
    unfold smallExponent
    split
    · rename_i he; subst p
      apply divides_universalPeriod _ _ (by positivity)
      rw [show 2*(2*B)=4*B by omega]
      exact Nat.pow_log_le_self 2 (by omega)
    · split
      · rename_i he; subst p
        apply divides_universalPeriod _ _ (by positivity)
        rw [show 2*(2*B)=4*B by omega]
        exact Nat.pow_log_le_self 3 (by omega)
      · split
        · simpa using (Nat.mem_primeFactors.mp hp).2.1
        · simp
  · simp only [smallExponent,ite_true]
    exact Nat.le_log_of_pow_le (by decide : 1<2) (by norm_num; omega)
  · have hzero (p : ℕ) (_hp : p ∈ L.primeFactors) (he : p ∉ ({2,3,5,7,11} : Finset ℕ)) :
        smallExponent B p = 0 := by
      simp at he
      simp [smallExponent,he]
    rw [← Finset.prod_subset hsub (fun p hp he => by rw [hzero p hp he]; simp),
        ← Finset.prod_subset hsub (fun p hp he => by rw [hzero p hp he]; simp)]
    exact small_estimate B hB

end ElasticMathematics.Factor035

namespace ElasticMathematics.SmallDiscrepancy035
open Finset
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

def cnt (L d : ℕ) : ℕ → ℕ
| 0 => 0
| n+1 => cnt L d n + if (n+1).gcd L = d then 1 else 0

def labels12 : List ℕ := [1,2,3,4,6,12]
def labels840 : List ℕ :=
  [1,2,3,4,5,6,7,8,10,12,14,15,20,21,24,28,30,35,40,42,56,60,70,84,
   105,120,140,168,210,280,420,840]

def debt (L s d : ℕ) := 2 * (s * cnt L d L - L * cnt L d s)

def sampled (B L W k j : ℕ) (D : List ℕ) : Prop :=
  L * (2 * ((L + j*k + k - 1) / (2 * B))) + (D.map (debt L (j*k))).sum ≤ (L+j*k)*W

instance (B L W k j : ℕ) (D : List ℕ) : Decidable (sampled B L W k j D) := by
  unfold sampled
  infer_instance

theorem cover840 : (List.range 840).all (fun i => labels840.contains ((i+1).gcd 840)) := by decide +kernel
theorem samples840 : (List.range 10).all (fun j => decide (sampled 2 840 473 84 j labels840)) := by
  decide +kernel
theorem cover12 : (List.range 12).all (fun i => labels12.contains ((i+1).gcd 12)) := by decide +kernel
theorem samples12 : (List.range 12).all (fun j => decide (sampled 1 12 14 1 j labels12)) := by
  decide +kernel

def pref (w : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.range n, w (i+1)

theorem split (L n : ℕ) (w : ℕ → ℕ)
    (hg : ∀ n, 0<n → w n = w (n.gcd L)) :
    pref w (L+n) = pref w L + pref w n := by
  unfold pref
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  have h : L+i+1 = i+1+1*L := by omega
  rw [hg (L+i+1) (by omega), hg (i+1) (by omega), h, Nat.gcd_add_mul_right_left]

theorem decompose (L n : ℕ) (w : ℕ → ℕ) (D : List ℕ)
    (hg : ∀ n, 0<n → w n = w (n.gcd L))
    (hD : (List.range L).all (fun i => D.contains ((i+1).gcd L)))
    (hn : n≤L) :
    pref w n = ∑ d ∈ D.toFinset, cnt L d n * w d := by
  induction n with
  | zero => simp [pref,cnt]
  | succ n ih =>
    have hd : (n+1).gcd L ∈ D.toFinset :=
      List.mem_toFinset.mpr (List.contains_iff_mem.mp ((List.all_eq_true.mp hD)
        n (List.mem_range.mpr (by omega))))
    have hstep : pref w (n+1) = pref w n + w (n+1) := sum_range_succ _ _
    rw [hstep,ih (by omega),hg (n+1) (by omega)]
    simp only [cnt, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
    simp [hd]

/-- Upper-bound the cost lost in a prefix relative to its pro rata share.
Each gcd class can contribute at most twice its deficit in multiplicity. -/
theorem discrepancy (L s : ℕ) (w : ℕ → ℕ) (D : List ℕ)
    (hb : ∀ n, w n ≤ 2) (hg : ∀ n, 0<n → w n = w (n.gcd L))
    (hD : (List.range L).all (fun i => D.contains ((i+1).gcd L)))
    (hnd : D.Nodup) (hs : s≤L) :
    s * pref w L ≤ L * pref w s + (D.map (debt L s)).sum := by
  rw [decompose L L w D hg hD le_rfl, decompose L s w D hg hD hs,
    ← List.sum_toFinset _ hnd,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro d _
  rw [← mul_assoc, ← mul_assoc]
  have h := Nat.mul_le_mul_left (s * cnt L d L - L * cnt L d s) (hb d)
  rw [Nat.mul_sub_right_distrib] at h
  unfold debt
  omega

/-- A single sampled discrepancy bound certifies an entire interval of
prefixes. For period 840 this cuts verification from 840 samples to ten. -/
theorem useSample (B L W k j r : ℕ) (w : ℕ → ℕ) (D : List ℕ)
    (hb : ∀ n, w n ≤ 2) (hg : ∀ n, 0<n → w n = w (n.gcd L))
    (hD : (List.range L).all (fun i => D.contains ((i+1).gcd L)))
    (hnd : D.Nodup) (hw : W ≤ pref w L) (hr : r < L)
    (hl : j*k ≤ r) (hu : r < j*k+k)
    (hs : sampled B L W k j D) :
    2*((L+r)/(2*B)) ≤ pref w L + pref w r := by
  have hd := discrepancy L (j*k) w D hb hg hD hnd (by omega)
  have hm : pref w (j*k) ≤ pref w r :=
    sum_le_sum_of_subset (range_mono hl)
  have ht : 2*((L+r)/(2*B)) ≤ 2*((L+j*k+k-1)/(2*B)) :=
    Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega))
  have hw' := Nat.mul_le_mul_left (L+j*k) hw
  rw [Nat.add_mul L (j*k) (pref w L)] at hw'
  have ht' := Nat.mul_le_mul_left L ht
  have hm' := Nat.mul_le_mul_left L hm
  apply Nat.le_of_mul_le_mul_left _ (show 0<L by omega)
  rw [Nat.mul_add]
  unfold sampled at hs
  omega

theorem base (B L r : ℕ) (h : (B=1 ∧ L=12) ∨ (B=2 ∧ L=840)) (hr : r<L)
    (w : ℕ → ℕ) (hb : ∀ n, w n ≤ 2) (hg : ∀ n, 0<n → w n = w (n.gcd L))
    (hA : 9*L ≤ 8*B*pref w L) :
    2*((L+r)/(2*B)) ≤ pref w L + pref w r := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have cert := of_decide_eq_true ((List.all_eq_true.mp samples12) r (List.mem_range.mpr hr))
    exact useSample 1 12 14 1 r r w labels12 hb hg cover12 (by decide +kernel)
      (by omega) hr (by omega) (by omega) cert
  · have cert := of_decide_eq_true ((List.all_eq_true.mp samples840) (r/84)
      (List.mem_range.mpr (by omega)))
    exact useSample 2 840 473 84 (r/84) r w labels840 hb hg cover840 (by decide +kernel)
      (by omega) hr (by omega) (by omega) cert

/-- For either small period, weighted mean at least 9/(8B) suffices
for the lower bound on every prefix of length at least one period. -/
theorem small (B L N : ℕ) (h : (B=1 ∧ L=12) ∨ (B=2 ∧ L=840)) (hN : L ≤ N)
    (w : ℕ→ℕ) (hb : ∀ n, w n ≤ 2) (hg : ∀ n, 0<n → w n=w (n.gcd L))
    (hA : 9*L ≤ 8*B*(∑ i ∈ Finset.range L, w (i+1))) :
    2*(N/(2*B)) ≤ ∑ i ∈ Finset.range N, w (i+1) := by
  change 9*L ≤ 8*B*pref w L at hA
  change 2*(N/(2*B)) ≤ pref w N
  have hpos : 0<L := by omega
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have eq : N = L + (N-L) := by omega
    rw [eq, split L (N-L) w hg]
    by_cases hs : N-L < L
    · exact base B L (N-L) h hs w hb hg hA
    · have hi := ih (N-L) (by omega) (by omega)
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

end ElasticMathematics.SmallDiscrepancy035

namespace ElasticMathematics.Large035
open Density035 Blocks035 Threshold035 Fourier035
open scoped BigOperators

theorem arithmetic (B L N P Q T : ℕ) (hB : 0<B) (hL : 0<L) (hN : L≤N)
    (hf : 4*B*(T+1) ≤ L) (hA : 9*L ≤ 8*B*P) (hD : 2*N*P ≤ 2*L*Q+L*(T+1)) :
    2*(N/(2*B)) ≤ Q := by
  have h : N ≤ B*Q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*L by omega)
    have h1 := Nat.mul_le_mul_left N hA
    have h2 := Nat.mul_le_mul_left (4*B) hD
    have h3 := Nat.mul_le_mul_left L (hf.trans hN)
    linarith only [h1,h2,h3]
  apply Nat.le_of_mul_le_mul_left _ hB
  rw [←Nat.mul_assoc, Nat.mul_comm B]
  exact (Nat.mul_div_le N (2*B)).trans h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
theorem long_prefix (B N : ℕ) (hp : 0<B) (hN : L B ≤ N)
    (w : ℕ→ℕ) (hb : ∀ n, w n ≤ 2) (hg : ∀ n, 0<n → w n=w (n.gcd (L B)))
    (hA : 9*L B ≤ 8*B*(∑ i ∈ Finset.range (L B), w (i+1))) :
    2*(N/(2*B)) ≤ ∑ i ∈ Finset.range N, w (i+1) := by
  by_cases hB : 3 ≤ B
  · exact arithmetic _ _ _ _ _ _ hp (Lpos B) hN (Factor035.factor_bound B hB)
      hA (Discrepancy035.discrepancy _ _ (Lpos B) w hb hg)
  apply SmallDiscrepancy035.small B (L B) N _ hN w hb hg hA
  rcases (show B=1 ∨ B=2 by omega) with rfl | rfl
  · exact Or.inl ⟨rfl,by decide +kernel⟩
  · exact Or.inr ⟨rfl,by decide +kernel⟩

theorem weight (B L : ℕ) [NeZero L] (f : ZMod L → ℤ)
    (hb : ∀ x, |f x| ≤ 2*(B:ℤ)) (hm : 9*(L:ℤ) ≤ 8*∑ x, |f x|) :
    9*L ≤ 8*B * ∑ i ∈ Finset.range L, unitCost B (f ((↑(i+1:ℕ)):ZMod L)) := by
  have ht := abs_le_cost (B:ℤ) (by omega) f hb
  have h : 9*L ≤ 8*B * cost (B:ℤ) f := by
    zify
    linarith only [ht,hm]
  rw [cost_unit_sum,←cycle_sum L (fun x => unitCost B (f x))] at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem large (B N : ℕ) (hp : 0<B) (hN : L B ≤ N) [NeZero (L B)] (a : ℕ→ℤ)
    (hb : ∀ x, |periodicGhost (L B) a x| ≤ 2*(B:ℤ))
    (hm : 9*((L B:ℕ):ℤ) ≤ 8*∑ x, |periodicGhost (L B) a x|) :
    2*(N/(2*B)) ≤ prefixCost B N (fun n => periodicGhost (L B) a n) := by
  rw [prefix_range]
  apply long_prefix B N hp hN (fun n => unitCost B (periodicGhost (L B) a n))
    _ _ (weight B (L B) _ hb hm)
  · intro n
    dsimp only [unitCost]
    split_ifs <;> omega
  · intro n _
    simp only [ghost_periodicValue, Nat.gcd_assoc, Nat.gcd_self]

end ElasticMathematics.Large035
