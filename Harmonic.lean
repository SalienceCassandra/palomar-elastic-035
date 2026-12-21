module

public import Residue
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Integral characters at small mean and the coset lower bound
-/

@[expose] public section

namespace ElasticMathematics.Abelian035
open scoped BigOperators
open AddChar Classical Mixed035 Threshold035
variable {G : Type*} [AddCommGroup G] [Fintype G]

def Virtual (f : G → ℤ) : Prop :=
  ∃ a : AddChar G ℂ → ℤ, ∀ x, (f x : ℂ) = ∑ χ, (a χ : ℂ) * χ x

/-- Orthogonality isolates each coefficient with its exact normalization. -/
theorem coefficient (f : G → ℤ) (a : AddChar G ℂ → ℤ)
    (ha : ∀ x, (f x : ℂ) = ∑ χ, (a χ : ℂ) * χ x) (ψ : AddChar G ℂ) :
    (∑ x, (f x : ℂ) * (-ψ) x) = (a ψ : ℂ) * Fintype.card G := by
  simp_rw [ha,Finset.sum_mul,mul_assoc,← AddChar.add_apply,← sub_eq_add_neg]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,AddChar.sum_eq_ite,sub_eq_zero]
  simp [mul_ite]

/-- The index-weighted indicator is the permutation character on G/H. -/
noncomputable def cosetChar (H : AddSubgroup G) (x : G) : ℤ :=
  if x ∈ H then H.index else 0

/-- Inflate the regular character of G/H via the quotient map. -/
theorem coset_virtual (H : AddSubgroup G) : Virtual (cosetChar H) := by
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let lift : AddChar (G ⧸ H) ℂ → AddChar G ℂ :=
    fun ψ => ψ.compAddMonoidHom (QuotientAddGroup.mk' H)
  refine ⟨fun χ => ∑ ψ, if lift ψ = χ then (1:ℤ) else 0, ?_⟩
  intro x
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hs (ψ : AddChar (G ⧸ H) ℂ) :
      (∑ χ : AddChar G ℂ, (if lift ψ = χ then (1:ℂ) else 0) * χ x) =
        ψ (x : G ⧸ H) := by
    simp [ite_mul,lift]
  simp_rw [hs]
  rw [AddChar.sum_apply_eq_ite]
  simp [QuotientAddGroup.eq_zero_iff,cosetChar,H.index_eq_card,Nat.card_eq_fintype_card]

end ElasticMathematics.Abelian035

namespace ElasticMathematics.Virtual035
open scoped BigOperators
open Classical Abelian035 Fourier035

theorem virtual_expansion (L : ℕ) [NeZero L] {ι : Type*} [Fintype ι]
    (H : ι → AddSubgroup (ZMod L)) (a : ι → ℤ) :
    Virtual (virtualChar L H a) := by
  have h (i : ι) := coset_virtual (H i)
  unfold Virtual at h
  choose b hb using h
  refine ⟨fun χ => ∑ i, a i * b i χ, ?_⟩
  intro x
  have he : (virtualChar L H a x : ℂ) = ∑ i, (a i : ℂ) * (cosetChar (H i) x : ℂ) := by
    unfold virtualChar cosetChar
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp [mul_comm]
  rw [he]
  simp_rw [hb, Finset.mul_sum]
  push_cast
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem periodic_virtual (L : ℕ) [NeZero L] (a : ℕ → ℤ) :
    Abelian035.Virtual (Fourier035.periodicGhost L a) := by
  rw [periodicGhost_eq_virtual]
  exact virtual_expansion L _ _

end ElasticMathematics.Virtual035

namespace ElasticMathematics.Small035
open scoped BigOperators
open AddChar Classical Abelian035
variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem distance (u : ℂ) (hu : ‖u‖ = 1) :
    ‖1-u‖^2 = 2 * (1-u.re) := by
  have t := Complex.sq_norm_sub_sq_re (1-u)
  have s := Complex.sq_norm_sub_sq_re u
  rw [hu] at s
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im] at t
  linarith

private theorem triangle (u v : ℂ) (hu : ‖u‖ = 1) :
    ‖1-u*v‖ ≤ ‖1-u‖ + ‖1-v‖ := by
  calc
    _ = ‖(1-u)+u*(1-v)‖ := by congr 1; ring
    _ ≤ ‖1-u‖ + ‖u*(1-v)‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul,hu,one_mul]

theorem phase (u v w : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    1 - (u*v*w).re ≤ 3 * ((1-u.re)+(1-v.re)+(1-w.re)) := by
  have huv : ‖u*v‖ = 1 := by rw [norm_mul,hu,hv,one_mul]
  have huvw : ‖u*v*w‖ = 1 := by rw [norm_mul,huv,hw,one_mul]
  have h : ‖1-u*v*w‖ ≤ ‖1-u‖ + ‖1-v‖ + ‖1-w‖ :=
    (triangle (u*v) w huv).trans (add_le_add_left (triangle u v hu) _)
  have t := pow_le_pow_left₀ (norm_nonneg _) h 2
  have aux (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    nlinarith [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]
  have hh := t.trans (aux _ _ _)
  rw [distance _ huvw,distance _ hu,distance _ hv,distance _ hw] at hh
  linarith

theorem signed_phase (t : ℝ) (u v w : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    3 * (t*u.re + t*v.re + t*w.re) ≤ 8*|t| + t*(u*v*w).re := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
    linarith only [mul_le_mul_of_nonneg_left (phase u v w hu hv hw) h]
  · rw [abs_of_nonpos h]
    have hh := phase (-u) (-v) (-w) (by simpa) (by simpa) (by simpa)
    rw [neg_mul_neg,mul_neg,Complex.neg_re,Complex.neg_re,Complex.neg_re,Complex.neg_re] at hh
    linarith only [mul_le_mul_of_nonpos_left hh h]

private theorem coeff_bound (f : G → ℤ) (a : AddChar G ℂ → ℤ)
    (ha : ∀ x, (f x : ℂ) = ∑ χ, (a χ : ℂ) * χ x) (χ : AddChar G ℂ) :
    |a χ| * (Fintype.card G : ℤ) ≤ ∑ x, |f x| := by
  have h : |(a χ : ℝ)| * (Fintype.card G : ℝ) ≤ ∑ x, |(f x : ℝ)| := by
    calc
      _ = ‖(a χ : ℂ) * Fintype.card G‖ := by
        rw [norm_mul,Complex.norm_intCast,Complex.norm_natCast]
      _ = ‖∑ x, (f x : ℂ) * (-χ) x‖ := by rw [coefficient f a ha]
      _ ≤ ∑ x, ‖(f x : ℂ) * (-χ) x‖ := norm_sum_le _ _
      _ = _ := by simp [Complex.norm_intCast]
  exact_mod_cast h

private theorem coeff_unit (f : G → ℤ) (a : AddChar G ℂ → ℤ)
    (ha : ∀ x, (f x : ℂ) = ∑ χ, (a χ : ℂ) * χ x)
    (hs : 8 * (∑ x, |f x|) < 9 * (Fintype.card G : ℤ))
    (χ : AddChar G ℂ) (hχ : a χ ≠ 0) : |a χ| = 1 := by
  have h := coeff_bound f a ha χ
  by_contra hn
  have hab : 2 ≤ |a χ| := by
    rcases abs_cases (a χ) with ⟨e,_⟩ | ⟨e,_⟩ <;> omega
  have hh := mul_le_mul_of_nonneg_right hab (Int.natCast_nonneg (Fintype.card G))
  omega

noncomputable def signedChar (k : ℤ) (χ : AddChar G ℂ) (x : G) : ℂ :=
  (k : ℂ) * (-χ) x

private theorem norm_signedChar (k : ℤ) (hk : |k| = 1) (χ : AddChar G ℂ) (x : G) :
    ‖signedChar k χ x‖ = 1 := by
  rw [signedChar,norm_mul,Complex.norm_intCast,AddChar.norm_apply,mul_one]
  exact_mod_cast hk

private theorem neg_re (k : ℤ) (χ : AddChar G ℂ) (x : G) :
    (signedChar k (-χ) x).re = (signedChar k χ x).re := by
  rw [signedChar,neg_neg,signedChar,AddChar.neg_apply',AddChar.inv_apply_eq_conj]
  simp only [Complex.mul_re, Complex.intCast_im, zero_mul,Complex.conj_re]

omit [Fintype G] in
private theorem signed_mul (a b c : ℤ) (χ ψ θ : AddChar G ℂ) (x : G) :
    signedChar a χ x * signedChar b ψ x * signedChar c (-θ) x =
      signedChar (a*b*c) (χ+ψ-θ) x := by
  unfold signedChar
  rw [show -(χ+ψ-θ) = -χ + -ψ + θ by abel, neg_neg,AddChar.add_apply,AddChar.add_apply]
  push_cast
  ring

private theorem sum_signed (f : G → ℤ) (a : AddChar G ℂ → ℤ)
    (ha : ∀ x, (f x : ℂ) = ∑ χ, (a χ : ℂ) * χ x) (k : ℤ) (χ : AddChar G ℂ) :
    (∑ x, (f x : ℝ) * (signedChar k χ x).re) =
      (k : ℝ) * (a χ : ℝ) * Fintype.card G := by
  have h := congrArg Complex.re (coefficient f a ha χ)
  simp only [Complex.re_sum,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
    Complex.natCast_re,zero_mul,sub_zero] at h
  simp only [signedChar,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero]
  rw [mul_assoc, ← h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem sum_active (f : G → ℤ) (a : AddChar G ℂ → ℤ)
    (ha : ∀ x, (f x : ℂ) = ∑ χ, (a χ : ℂ) * χ x)
    (χ : AddChar G ℂ) (hχ : |a χ| = 1) :
    (∑ x, (f x : ℝ) * (signedChar (a χ) χ x).re) = (Fintype.card G : ℝ) := by
  have hh : (a χ : ℝ) * (a χ : ℝ) = 1 := by
    have hi : a χ * a χ = 1 := by
      rw [← abs_mul_abs_self, hχ, one_mul]
    exact_mod_cast hi
  rw [sum_signed f a ha,hh,one_mul]

/-- If the mean absolute value of an integral virtual character is below
9/8 then every nonzero coefficient is a sign. The product of any three
active signs equals the coefficient at the corresponding ternary difference. -/
theorem small (f : G → ℤ) (a : AddChar G ℂ → ℤ)
    (ha : ∀ x, (f x : ℂ) = ∑ χ, (a χ : ℂ) * χ x)
    (hs : 8 * (∑ x, |f x|) < 9 * (Fintype.card G : ℤ)) :
    (∀ χ, a χ ≠ 0 → |a χ| = 1) ∧ (∀ χ ψ θ, a χ ≠ 0 → a ψ ≠ 0 → a θ ≠ 0 →
      a (χ + ψ - θ) = a χ * a ψ * a θ) := by
  have unit := coeff_unit f a ha hs
  refine ⟨unit, ?_⟩
  intro χ ψ θ hx hy hz
  have h₁ := unit χ hx
  have h₂ := unit ψ hy
  have h₃ := unit θ hz
  have hp (x : G) := signed_phase (f x)
    (signedChar (a χ) χ x) (signedChar (a ψ) ψ x) (signedChar (a θ) (-θ) x)
    (norm_signedChar _ h₁ _ _) (norm_signedChar _ h₂ _ _) (norm_signedChar _ h₃ _ _)
  simp_rw [signed_mul,neg_re] at hp
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hp x)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    sum_active f a ha χ h₁,sum_active f a ha ψ h₂,sum_active f a ha θ h₃,
    Finset.sum_add_distrib,← Finset.mul_sum,sum_signed f a ha] at hsum
  let k := a χ * a ψ * a θ
  let η := χ + ψ - θ
  have hab : |k| = 1 := by simp [k,abs_mul,h₁,h₂,h₃]
  have hℤ : 3 * ((Fintype.card G : ℤ) + Fintype.card G + Fintype.card G) ≤
      8 * (∑ x, |f x|) + k * a η * Fintype.card G := by
    unfold k η
    exact_mod_cast hsum
  have hprod : 0 < k * a η := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg h (Int.natCast_nonneg (Fintype.card G))
    omega
  have hn : a η ≠ 0 := by
    intro h
    simp [h] at hprod
  have hc := unit η hn
  change a η = k
  have hor : k = 1 ∨ k = -1 := by
    rcases abs_cases k with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  rcases hor with h | h <;> rw [h] at hprod ⊢ <;>
    rcases abs_cases (a η) with ⟨e,_⟩ | ⟨e,_⟩ <;> omega

end ElasticMathematics.Small035

namespace ElasticMathematics.Coset035
open AddChar Classical Abelian035
variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
/-- A difference of two active frequencies translates all the coefficients
by the same sign. The zero coefficients are preserved by the inverse shift. -/
private theorem shift (a : AddChar G ℂ → ℤ)
    (ht : ∀ χ ψ θ, a χ ≠ 0 → a ψ ≠ 0 → a θ ≠ 0 → a (χ + ψ - θ) = a χ * a ψ * a θ)
    (χ ψ θ : AddChar G ℂ) (hψ : a ψ ≠ 0) (hθ : a θ ≠ 0) :
    a (χ + (ψ - θ)) = a χ * a ψ * a θ := by
  rw [← add_sub_assoc]
  by_cases hc : a χ = 0
  · rw [hc,zero_mul,zero_mul]
    by_contra hz
    have e := ht _ _ _ hz hθ hψ
    rw [sub_add_cancel,add_sub_cancel_right,hc] at e
    exact mul_ne_zero (mul_ne_zero hz hθ) hψ e.symm
  · exact ht χ ψ θ hc hψ hθ

/-- Translating the spectrum fixes the corresponding signed phase
at every point of the support. -/
private theorem phase (f : G → ℤ) (a : AddChar G ℂ → ℤ)
    (ha : ∀ x, (f x : ℂ) = ∑ χ, (a χ : ℂ) * χ x)
    (ht : ∀ χ ψ θ, a χ ≠ 0 → a ψ ≠ 0 → a θ ≠ 0 → a (χ + ψ - θ) = a χ * a ψ * a θ)
    (ψ θ : AddChar G ℂ) (hψ : a ψ ≠ 0) (hθ : a θ ≠ 0) (x : G) (hx : f x ≠ 0) :
    ((a ψ : ℂ) * (a θ : ℂ)) * (ψ - θ) x = 1 := by
  have hfx : (f x : ℂ) ≠ 0 := by exact_mod_cast hx
  apply mul_left_cancel₀ hfx
  rw [mul_one,ha x,Finset.sum_mul]
  calc
    _ = ∑ χ, (a (χ + (ψ - θ)) : ℂ) * (χ + (ψ - θ)) x := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [shift a ht χ ψ θ hψ hθ, AddChar.add_apply]
      push_cast
      ring
    _ = _ := Equiv.sum_comp (Equiv.addRight (ψ - θ)) (fun χ => (a χ : ℂ) * χ x)

/-- Summation of a constant over a translate of a subgroup. -/
private theorem coset_sum (H : AddSubgroup G) (x₀ : G) (z : ℂ) :
    (∑ x : G, if x - x₀ ∈ H then z else 0) = (Nat.card H : ℂ) * z := by
  have eq := Equiv.sum_comp (Equiv.addRight x₀) (fun x => if x - x₀ ∈ H then z else 0)
  rw [← eq]
  simp only [Equiv.coe_addRight,add_sub_cancel_right]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
      Nat.card_eq_fintype_card]

/-- A nonzero integral Fourier expansion satisfying the signed ternary
relation has constant absolute value, equal to the index, on a single coset.
It vanishes on the complement. -/
theorem spectral_coset (f : G → ℤ) (a : AddChar G ℂ → ℤ)
    (ha : ∀ x, (f x : ℂ) = ∑ χ, (a χ : ℂ) * χ x) (hne : f ≠ 0)
    (hs : ∀ χ, a χ ≠ 0 → |a χ| = 1)
    (ht : ∀ χ ψ θ, a χ ≠ 0 → a ψ ≠ 0 → a θ ≠ 0 → a (χ + ψ - θ) = a χ * a ψ * a θ) :
    ∃ (H : AddSubgroup G) (x₀ : G), ∀ x, |f x| = if x - x₀ ∈ H then (H.index : ℤ) else 0 := by
  have ex : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨x₀, hx₀⟩ := ex
  have ea : ∃ χ, a χ ≠ 0 := by
    by_contra! h
    have hh := ha x₀
    simp [h] at hh
    exact hx₀ hh
  obtain ⟨θ, hθ⟩ := ea
  let H : AddSubgroup G := {
    carrier := {y | ∀ χ, a χ ≠ 0 → (χ - θ) y = 1}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy χ hc
      rw [AddChar.map_add_eq_mul, hx χ hc, hy χ hc, one_mul]
    neg_mem' := by
      intro x hx χ hc
      rw [AddChar.map_neg_eq_inv, hx χ hc, inv_one]
  }
  have hmem (x : G) (hx : f x ≠ 0) : x - x₀ ∈ H := by
    intro χ hc
    have nz : (a χ : ℂ) * (a θ : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hc hθ
    have he := mul_left_cancel₀ nz ((phase f a ha ht χ θ hc hθ x hx).trans
      (phase f a ha ht χ θ hc hθ x₀ hx₀).symm)
    rw [AddChar.map_sub_eq_div, he, div_self]
    exact (AddChar.val_isUnit _ _).ne_zero
  have hval (x : G) : (f x : ℂ) * (-θ) x =
      if x - x₀ ∈ H then (f x₀ : ℂ) * (-θ) x₀ else 0 := by
    split_ifs with h
    · simp_rw [ha, Finset.sum_mul, mul_assoc, ← AddChar.add_apply, ← sub_eq_add_neg]
      apply Finset.sum_congr rfl
      intro χ _
      by_cases hc : a χ = 0
      · simp [hc]
      · have he := AddChar.map_add_eq_mul (χ - θ) (x - x₀) x₀
        rw [sub_add_cancel, h χ hc, one_mul] at he
        rw [he]
    · have hf : f x = 0 := by
        by_contra he
        exact h (hmem x he)
      simp [hf]
  have hz := coefficient f a ha θ
  rw [Finset.sum_congr rfl (fun x _ => hval x), coset_sum] at hz
  have hab := congrArg norm hz
  have hθ' : |(a θ : ℝ)| = 1 := by exact_mod_cast hs θ hθ
  simp [Complex.norm_intCast, hθ'] at hab
  have heq : (Nat.card H : ℤ) * |f x₀| = (Fintype.card G : ℤ) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast hab
  have hc := H.index_mul_card
  rw [Nat.card_eq_fintype_card (α := G), mul_comm] at hc
  have hn : (Nat.card H : ℤ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
  have hm : |f x₀| = (H.index : ℤ) := by
    apply mul_left_cancel₀ hn
    rw [heq]
    exact_mod_cast hc.symm
  refine ⟨H, x₀, fun x => ?_⟩
  have eq := congrArg norm (hval x)
  split_ifs at eq ⊢
  · simp [Complex.norm_intCast] at eq
    exact (show |f x| = |f x₀| by exact_mod_cast eq).trans hm
  · simp [Complex.norm_intCast] at eq
    simp [eq]

end ElasticMathematics.Coset035

namespace ElasticMathematics.CosetPrefix035
open Blocks035 Classical

private theorem hit (L : ℕ) [NeZero L] (H : AddSubgroup (ZMod L)) (x₀ : ZMod L) (k : ℕ) :
    ∃ r < H.index, ((↑(k * H.index + r + 1) : ZMod L) - x₀) ∈ H := by
  let n := (x₀ - 1).val
  let r := n % H.index
  let q := n / H.index
  have hx : (r : ZMod L) + (H.index : ZMod L) * q + 1 = x₀ := by
    have h : r + H.index * q = n := Nat.mod_add_div n H.index
    rw [← Nat.cast_mul, ← Nat.cast_add, h]
    simp [n]
  refine ⟨r, Nat.mod_lt _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite), ?_⟩
  have he : ((↑(k * H.index + r + 1) : ZMod L) - x₀) =
      H.index • ((k : ZMod L) - q) := by
    rw [← hx, nsmul_eq_mul]
    push_cast
    ring
  rw [he, ← QuotientAddGroup.eq_zero_iff]
  change (QuotientAddGroup.mk' H) (H.index • ((k : ZMod L) - q)) = 0
  rw [map_nsmul, H.index_eq_card]
  exact card_nsmul_eq_zero'

theorem lower (L B N : ℕ) [NeZero L] (hp : 0 < B) (f : ZMod L → ℤ)
    (hb : ∀ x, |f x| ≤ 2*(B:ℤ)) (H : AddSubgroup (ZMod L)) (x₀ : ZMod L)
    (hs : ∀ x, |f x| = if x-x₀ ∈ H then (H.index:ℤ) else 0) :
    2*(N/(2*B)) ≤ prefixCost B N (fun n => f (n:ZMod L)) := by
  have hm : 0 < H.index := Nat.pos_of_ne_zero H.index_ne_zero_of_finite
  have hu := hb x₀
  rw [hs, sub_self, ite_eq_left H.zero_mem] at hu
  let c : ℕ := if B < H.index then 2 else 1
  have blocks (k : ℕ) : k*c ≤ ∑ i ∈ Finset.range (k*H.index), unitCost B (f (↑(i+1))) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Nat.succ_mul, Finset.sum_range_add]
      refine Nat.add_le_add ih ?_
      obtain ⟨r, hr, hrm⟩ := hit L H x₀ k
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => unitCost B (f (↑(k*H.index+i+1))))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr))
      have h := hs (↑(k*H.index+r+1))
      rw [ite_eq_left hrm] at h
      have hn : f (↑(k*H.index+r+1)) ≠ 0 := by
        intro he
        rw [he, abs_zero] at h
        omega
      simp only [unitCost, ite_eq_left hn, h, c]
      split_ifs <;> omega
  rw [prefix_range]
  have final (k : ℕ) (hk : k*H.index ≤ N) (hc : 2*(N/(2*B)) ≤ k*c) :
      2*(N/(2*B)) ≤ ∑ i ∈ Finset.range N, unitCost B (f (↑(i+1))) := by
    refine hc.trans ((blocks k).trans ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (by intros; omega)
  have hq : N/(2*B)*(2*B) ≤ N :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) hp)).mp le_rfl
  by_cases h : B < H.index
  · apply final (N/(2*B))
    · exact (Nat.mul_le_mul_left _ (show H.index ≤ 2*B by omega)).trans hq
    · simp [c,h,Nat.mul_comm]
  · apply final (2*(N/(2*B)))
    · rw [Nat.mul_comm 2 (N/(2*B)), Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (le_of_not_gt h))).trans hq
    · simp [c,h]

end ElasticMathematics.CosetPrefix035
