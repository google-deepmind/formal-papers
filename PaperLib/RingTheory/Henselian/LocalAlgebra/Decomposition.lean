module

public import PaperLib.RingTheory.Henselian.LocalAlgebra.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.Idempotents.Connected.Components

import TauCeti.RingTheory.AdjoinRoot.Charpoly
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.Idempotents.Projective
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Monically Indecomposable Polynomials and Connected-Component Decomposition

This module develops monically indecomposable polynomials over commutative rings, idempotent
splitting of `AdjoinRoot f` over local rings, finiteness and discreteness of connected components
of `PrimeSpectrum S` for module-finite algebras `S` over a Henselian local ring `R`, and the
canonical `R`-algebra product isomorphism `algEquivPiQuotientConnectedComponentsIdeal`.

## Main declarations

* `Polynomial.IsMonicIndecomposable`, `Polynomial.isMonicIndecomposable_def`,
  `Polynomial.isMonicIndecomposable_iff`,
  `Polynomial.Monic.exists_monic_mul_eq_of_isIdempotentElem`,
  `Polynomial.Monic.exists_list_prod_isMonicIndecomposable`,
  `Polynomial.Monic.isMonicIndecomposable_iff_irreducible`.
* `TauCeti.HenselianLocalRing.finite_connectedComponents_primeSpectrum_of_finite`,
  `TauCeti.HenselianLocalRing.discreteTopology_connectedComponents_primeSpectrum_of_finite`,
  `TauCeti.HenselianLocalRing.henselianLocalRing_quotient_connectedComponentsIdeal_of_finite`,
  `TauCeti.HenselianLocalRing.algEquivPiQuotientConnectedComponentsIdeal`,
  `TauCeti.HenselianLocalRing.algEquivPiQuotientConnectedComponentsIdeal_def`,
  `TauCeti.HenselianLocalRing.algEquivPiQuotientConnectedComponentsIdeal_apply`,
  `TauCeti.HenselianLocalRing.algEquivPiQuotientConnectedComponentsIdeal_symm_mk`.
-/

public section

open Polynomial IsLocalRing

/-! ### Monically Indecomposable Polynomials and Idempotent Splitting over Local Rings -/

namespace Polynomial

section MonicIndecomposable

variable {R : Type*} [CommRing R]

/-- A polynomial `f : R[X]` over a commutative ring `R` is **monically indecomposable** if `f` is
monic of degree `≥ 1` and admits no factorization `g * h = f` into monic factors of degree `≥ 1`. -/
def IsMonicIndecomposable (f : R[X]) : Prop :=
  f.Monic ∧ 1 ≤ f.natDegree ∧
    ¬ ∃ g h : R[X], g.Monic ∧ h.Monic ∧ 1 ≤ g.natDegree ∧ 1 ≤ h.natDegree ∧ g * h = f

/-- Unfolding equation for `Polynomial.IsMonicIndecomposable`. -/
theorem isMonicIndecomposable_def (f : R[X]) :
    f.IsMonicIndecomposable =
      (f.Monic ∧ 1 ≤ f.natDegree ∧
        ¬ ∃ g h : R[X], g.Monic ∧ h.Monic ∧ 1 ≤ g.natDegree ∧ 1 ≤ h.natDegree ∧ g * h = f) :=
  (rfl)

/-- Characterization of `Polynomial.IsMonicIndecomposable` as monicity, positive degree, and
absence of a factorization into two monic polynomials of positive degree. -/
@[simp, grind =]
theorem isMonicIndecomposable_iff {f : R[X]} :
    f.IsMonicIndecomposable ↔
      f.Monic ∧ 1 ≤ f.natDegree ∧
        ¬ ∃ g h : R[X], g.Monic ∧ h.Monic ∧ 1 ≤ g.natDegree ∧ 1 ≤ h.natDegree ∧ g * h = f :=
  (Iff.rfl)

/-- Over a local ring `R`, if `f : R[X]` is monic and `AdjoinRoot f` contains an idempotent `e` with
`e ≠ 0` and `e ≠ 1`, then `f = g * h` for monic polynomials `g, h : R[X]` of positive degree. -/
theorem Monic.exists_monic_mul_eq_of_isIdempotentElem [IsLocalRing R] {f : R[X]} (hf : f.Monic)
    {e : AdjoinRoot f} (he : IsIdempotentElem e) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    ∃ g h : R[X], g.Monic ∧ h.Monic ∧ 1 ≤ g.natDegree ∧ 1 ≤ h.natDegree ∧ g * h = f := by
  let S := AdjoinRoot f
  have : Module.Free R S := hf.free_adjoinRoot
  have : Module.Finite R S := hf.finite_adjoinRoot
  let P₁ : Submodule R S := (Ideal.span {e} : Ideal S).restrictScalars R
  let P₂ : Submodule R S := (Ideal.span {1 - e} : Ideal S).restrictScalars R
  have : Module.Projective R P₁ := he.projective_span_singleton_restrictScalars (k := R)
  have : Module.Projective R P₂ := he.one_sub.projective_span_singleton_restrictScalars (k := R)
  let p₁ : S →ₗ[R] P₁ :=
    (LinearMap.mulLeft R e).codRestrict P₁ fun x ↦ Ideal.mem_span_singleton.mpr ⟨x, rfl⟩
  let p₂ : S →ₗ[R] P₂ :=
    (LinearMap.mulLeft R (1 - e)).codRestrict P₂ fun x ↦ Ideal.mem_span_singleton.mpr ⟨x, rfl⟩
  have : Module.Finite R P₁ := Module.Finite.of_surjective p₁ fun ⟨_, hy⟩ ↦
    let ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hy; ⟨x, Subtype.ext hx.symm⟩
  have : Module.Finite R P₂ := Module.Finite.of_surjective p₂ fun ⟨_, hy⟩ ↦
    let ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hy; ⟨x, Subtype.ext hx.symm⟩
  have : Module.Free R P₁ := Module.free_of_projective_of_isLocalRing
  have : Module.Free R P₂ := Module.free_of_projective_of_isLocalRing
  have he_mul (x : P₁) : e * x.val = x.val := by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp x.property; rw [hy, ← mul_assoc, he.eq]
  have h1e_mul (x : P₂) : (1 - e) * x.val = x.val := by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp x.property; rw [hy, ← mul_assoc, he.one_sub.eq]
  have he_orth₁ (x : P₂) : e * x.val = 0 := by
    rw [← h1e_mul x, ← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul]
  have he_orth₂ (x : P₁) : (1 - e) * x.val = 0 := by
    rw [← he_mul x, ← mul_assoc, sub_mul, one_mul, he.eq, sub_self, zero_mul]
  let φ : S ≃ₗ[R] P₁ × P₂ := LinearEquiv.ofLinearMap (p₁.prod p₂) (P₁.subtype.coprod P₂.subtype)
    (LinearMap.ext fun ⟨x₁, x₂⟩ ↦ Prod.ext
      (Subtype.ext (by
        change e * (x₁.val + x₂.val) = x₁.val; rw [mul_add, he_mul, he_orth₁, add_zero]))
      (Subtype.ext (by
        change (1 - e) * (x₁.val + x₂.val) = x₂.val; rw [mul_add, he_orth₂, h1e_mul, zero_add])))
    (LinearMap.ext fun x ↦ by change e * x + (1 - e) * x = x; ring)
  let μ : Module.End R S := Algebra.lmul R S (AdjoinRoot.root f)
  let μ₁ : Module.End R P₁ := μ.restrict (p := P₁) (q := P₁) fun _ hy ↦
    (Ideal.span {e} : Ideal S).mul_mem_left (AdjoinRoot.root f) hy
  let μ₂ : Module.End R P₂ := μ.restrict (p := P₂) (q := P₂) fun _ hy ↦
    (Ideal.span {1 - e} : Ideal S).mul_mem_left (AdjoinRoot.root f) hy
  have hconj : φ.conj μ = μ₁.prodMap μ₂ :=
    LinearMap.ext fun ⟨x₁, x₂⟩ ↦ Prod.ext
      (Subtype.ext (by
        change e * (AdjoinRoot.root f * (x₁.val + x₂.val)) = AdjoinRoot.root f * x₁.val
        rw [mul_left_comm, mul_add, he_mul, he_orth₁, add_zero]))
      (Subtype.ext (by
        change (1 - e) * (AdjoinRoot.root f * (x₁.val + x₂.val)) = AdjoinRoot.root f * x₂.val
        rw [mul_left_comm, mul_add, he_orth₂, h1e_mul, zero_add]))
  have : Nontrivial P₁ := ⟨⟨⟨e, Ideal.mem_span_singleton_self e⟩, 0,
    fun h ↦ he0 (congrArg Subtype.val h)⟩⟩
  have : Nontrivial P₂ := ⟨⟨⟨1 - e, Ideal.mem_span_singleton_self (1 - e)⟩, 0,
    fun h ↦ sub_ne_zero.mpr he1.symm (congrArg Subtype.val h)⟩⟩
  refine ⟨μ₁.charpoly, μ₂.charpoly, LinearMap.charpoly_monic μ₁, LinearMap.charpoly_monic μ₂,
    ?_, ?_, ?_⟩
  · rw [LinearMap.charpoly_natDegree]; exact (Module.finrank_pos_iff_of_free R P₁).mpr inferInstance
  · rw [LinearMap.charpoly_natDegree]; exact (Module.finrank_pos_iff_of_free R P₂).mpr inferInstance
  · rw [← LinearMap.charpoly_prodMap, ← hconj, LinearEquiv.charpoly_conj,
      AdjoinRoot.charpoly_lmul_root hf]

/-- Over any commutative ring `R`, every monic polynomial `f : R[X]` is a finite list product of
monically indecomposable polynomials. -/
theorem Monic.exists_list_prod_isMonicIndecomposable {f : R[X]} (hf : f.Monic) :
    ∃ l : List R[X], (∀ g ∈ l, g.IsMonicIndecomposable) ∧ l.prod = f := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨[], by simp, Subsingleton.elim _ _⟩
  suffices key : ∀ d : ℕ, ∀ p : R[X], p.Monic → p.natDegree = d →
      ∃ l : List R[X], (∀ g ∈ l, g.IsMonicIndecomposable) ∧ l.prod = p from
    key f.natDegree f hf rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hp hdeg
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · exact ⟨[], by simp, (eq_one_of_monic_natDegree_zero hp hdeg).symm⟩
    · by_cases hind : p.IsMonicIndecomposable
      · exact ⟨[p], fun g hg ↦ (List.mem_singleton.mp hg) ▸ hind, List.prod_singleton⟩
      · rw [isMonicIndecomposable_iff] at hind
        push Not at hind
        obtain ⟨g, h, hg, hh, hg1, hh1, hgh⟩ := hind hp (hdeg ▸ hd_pos)
        have hsum : g.natDegree + h.natDegree = d := by rw [← hg.natDegree_mul hh, hgh, hdeg]
        obtain ⟨l₁, hl₁, hprod₁⟩ := ih g.natDegree (by omega) g hg rfl
        obtain ⟨l₂, hl₂, hprod₂⟩ := ih h.natDegree (by omega) h hh rfl
        exact ⟨l₁ ++ l₂, fun q hq ↦ (List.mem_append.mp hq).elim (hl₁ q) (hl₂ q),
          by rw [List.prod_append, hprod₁, hprod₂, hgh]⟩

/-- Over an integral domain `R`, a monic polynomial `f : R[X]` is monically indecomposable iff `f`
is irreducible in `R[X]`. -/
theorem Monic.isMonicIndecomposable_iff_irreducible [IsDomain R] {f : R[X]} (hf : f.Monic) :
    f.IsMonicIndecomposable ↔ Irreducible f := by
  constructor
  · rintro ⟨-, hf_deg, hno⟩
    have hf_nu : ¬ IsUnit f := by
      rw [hf.isUnit_iff]; rintro rfl; rw [natDegree_one] at hf_deg; omega
    refine ⟨hf_nu, fun p q hpq ↦ ?_⟩
    have hlc : p.leadingCoeff * q.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hpq, hf.leadingCoeff]
    let up : Rˣ := Units.mkOfMulEqOne p.leadingCoeff q.leadingCoeff hlc
    let uq : Rˣ := Units.mkOfMulEqOne q.leadingCoeff p.leadingCoeff (by rw [mul_comm, hlc])
    let p' : R[X] := C (↑up⁻¹ : R) * p
    let q' : R[X] := C (↑uq⁻¹ : R) * q
    have hp'_mon : p'.Monic := by
      change (C (↑up⁻¹ : R) * p).leadingCoeff = 1
      rw [leadingCoeff_mul, leadingCoeff_C]; exact up.inv_mul
    have hq'_mon : q'.Monic := by
      change (C (↑uq⁻¹ : R) * q).leadingCoeff = 1
      rw [leadingCoeff_mul, leadingCoeff_C]; exact uq.inv_mul
    have hp'q' : p' * q' = f := by
      have huv : (↑up⁻¹ : R) * (↑uq⁻¹ : R) = 1 := by
        apply (Units.mul_right_inj up).mp
        rw [← mul_assoc, up.mul_inv, one_mul, mul_one]
        apply (Units.mul_right_inj uq).mp
        rw [uq.mul_inv]; change 1 = q.leadingCoeff * p.leadingCoeff; rw [mul_comm, hlc]
      calc p' * q' = C ((↑up⁻¹ : R) * (↑uq⁻¹ : R)) * (p * q) := by simp only [p', q', C_mul]; ring
        _ = f := by rw [huv, C_1, one_mul, hpq]
    by_cases hp_pos : 1 ≤ p'.natDegree
    · by_cases hq_pos : 1 ≤ q'.natDegree
      · exact False.elim (hno ⟨p', q', hp'_mon, hq'_mon, hp_pos, hq_pos, hp'q'⟩)
      · right
        have hq'1 : q' = 1 := eq_one_of_monic_natDegree_zero hq'_mon (by omega)
        have hq_eq : q = C (↑uq : R) := by
          calc q = C (↑uq : R) * q' := by simp [q', ← mul_assoc, ← C_mul]
            _ = C (↑uq : R) := by rw [hq'1, mul_one]
        exact hq_eq ▸ uq.isUnit.map C
    · left
      have hp'1 : p' = 1 := eq_one_of_monic_natDegree_zero hp'_mon (by omega)
      have hp_eq : p = C (↑up : R) := by
        calc p = C (↑up : R) * p' := by simp [p', ← mul_assoc, ← C_mul]
          _ = C (↑up : R) := by rw [hp'1, mul_one]
      exact hp_eq ▸ up.isUnit.map C
  · intro hirr
    have hf_deg : 1 ≤ f.natDegree := by
      have hnu := hirr.not_isUnit; rw [hf.isUnit_iff] at hnu
      by_contra! h0; exact hnu (eq_one_of_monic_natDegree_zero hf (by omega))
    refine ⟨hf, hf_deg, fun ⟨g, h, hg, hh, hg1, hh1, hgh⟩ ↦ ?_⟩
    rcases hirr.isUnit_or_isUnit hgh.symm with hgu | hhu
    · rw [hg.isUnit_iff] at hgu; rw [hgu, natDegree_one] at hg1; omega
    · rw [hh.isUnit_iff] at hhu; rw [hhu, natDegree_one] at hh1; omega

end MonicIndecomposable

end Polynomial

/-! ### Connected-Component Product Decomposition of Finite Algebras -/

namespace TauCeti.HenselianLocalRing

section ConnectedComponentDecomposition

/-- Over a Henselian local ring `R`, the prime spectrum of every module-finite commutative
`R`-algebra `S` has finitely many connected components. -/
theorem finite_connectedComponents_primeSpectrum_of_finite (R S : Type*) [CommRing R]
    [HenselianLocalRing R] [CommRing S] [Algebra R S] [Module.Finite R S] :
    Finite (ConnectedComponents (PrimeSpectrum S)) := by
  classical
  let J : Ideal S := (maximalIdeal R).map (algebraMap R S)
  let Sbar := S ⧸ J
  have : Module.Finite R Sbar :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R J).toLinearMap Ideal.Quotient.mk_surjective
  have : Module.Finite (R ⧸ maximalIdeal R) Sbar := Module.Finite.of_restrictScalars_finite R _ _
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
  have : IsArtinianRing Sbar := IsArtinianRing.of_finite (R ⧸ maximalIdeal R) Sbar
  let _ : Fintype (ConnectedComponents (PrimeSpectrum Sbar)) := Fintype.ofFinite _
  let ebar : ConnectedComponents (PrimeSpectrum Sbar) → Sbar :=
    PrimeSpectrum.connectedComponentsIdempotent
  obtain ⟨u, ⟨hu, hue⟩, -⟩ :=
    PrimeSpectrum.completeOrthogonalIdempotents_connectedComponentsIdempotent
      |>.existsUnique_lift_of_henselianRing (J := J)
  let φ : S ≃+* ∀ j : ConnectedComponents (PrimeSpectrum Sbar), S ⧸ Ideal.span {1 - u j} :=
    RingEquiv.ofBijective (RingHom.pi fun j ↦ Ideal.Quotient.mk (Ideal.span {1 - u j}))
      hu.bijective_pi
  have hconn : ∀ j : ConnectedComponents (PrimeSpectrum Sbar),
      ConnectedSpace (PrimeSpectrum (S ⧸ Ideal.span {1 - u j})) := fun j ↦ by
    let Ij : Ideal S := Ideal.span {1 - u j}
    let T := S ⧸ Ij
    have hzl : PrimeSpectrum.zeroLocus (Ij.map (Ideal.Quotient.mk J) : Set Sbar) =
        PrimeSpectrum.zeroLocus (PrimeSpectrum.connectedComponentsIdeal j : Set Sbar) := by
      rw [show Ij.map (Ideal.Quotient.mk J) = Ideal.span {1 - ebar j} by
          rw [Ideal.map_span, Set.image_singleton, map_sub, map_one, hue],
        PrimeSpectrum.zeroLocus_span,
        PrimeSpectrum.zeroLocus_eq_basicOpen_of_isIdempotentElem _
          (PrimeSpectrum.isIdempotentElem_connectedComponentsIdempotent j).one_sub,
        sub_sub_cancel, PrimeSpectrum.basicOpen_connectedComponentsIdempotent,
        PrimeSpectrum.zeroLocus_connectedComponentsIdeal]
    let hspec : PrimeSpectrum (T ⧸ J.map (algebraMap S T)) ≃ₜ
        PrimeSpectrum (Sbar ⧸ PrimeSpectrum.connectedComponentsIdeal j) :=
      ((PrimeSpectrum.homeomorphOfRingEquiv (DoubleQuot.quotQuotEquivComm Ij J)).trans
        (PrimeSpectrum.quotientHomeomorphZeroLocus (Ij.map (Ideal.Quotient.mk J)))).trans
        ((Homeomorph.setCongr hzl).trans
          (PrimeSpectrum.quotientHomeomorphZeroLocus
            (PrimeSpectrum.connectedComponentsIdeal j)).symm)
    have hconn_quot : ConnectedSpace (PrimeSpectrum (T ⧸ J.map (algebraMap S T))) :=
      hspec.connectedSpace_iff.mpr inferInstance
    obtain ⟨p₀⟩ := hconn_quot.toNonempty
    have : Nontrivial (T ⧸ J.map (algebraMap S T)) := p₀.nontrivial
    have : Nontrivial T := (Ideal.Quotient.mk (J.map (algebraMap S T))).domain_nontrivial
    have hbij := TauCeti.HenselianRing.bijOn_quotient_mk_isIdempotentElem
      (S := T) (J.map (algebraMap S T))
    rw [TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one]
    intro e he
    have he_mk := he.map (Ideal.Quotient.mk (J.map (algebraMap S T)))
    rcases he_mk.eq_zero_or_eq_one_of_preconnectedSpace with h0 | h1
    · exact .inl (hbij.injOn he .zero (by simpa using h0))
    · exact .inr (hbij.injOn he .one (by simpa using h1))
  let hhomeo : (Σ j : ConnectedComponents (PrimeSpectrum Sbar),
      PrimeSpectrum (S ⧸ Ideal.span {1 - u j})) ≃ₜ PrimeSpectrum S :=
    (PrimeSpectrum.sigmaToPiHomeo _).trans (PrimeSpectrum.homeomorphOfRingEquiv φ).symm
  refine Finite.of_surjective
    (fun j ↦ ConnectedComponents.mk (hhomeo ⟨j, Classical.arbitrary _⟩)) fun C ↦ ?_
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe C
  obtain ⟨⟨j, q⟩, rfl⟩ := hhomeo.surjective p
  refine ⟨j, ?_⟩
  rw [ConnectedComponents.coe_eq_coe]
  exact connectedComponent_eq
    ((isPreconnected_range (hhomeo.continuous.comp continuous_sigmaMk)).subset_connectedComponent
      ⟨_, rfl⟩ ⟨q, rfl⟩)

/-- Over a Henselian local ring `R`, `ConnectedComponents (PrimeSpectrum S)` is discrete for every
module-finite commutative `R`-algebra `S`. -/
theorem discreteTopology_connectedComponents_primeSpectrum_of_finite (R S : Type*) [CommRing R]
    [HenselianLocalRing R] [CommRing S] [Algebra R S] [Module.Finite R S] :
    DiscreteTopology (ConnectedComponents (PrimeSpectrum S)) := by
  have := finite_connectedComponents_primeSpectrum_of_finite R S
  infer_instance

/-- Over a Henselian local ring `R`, each connected-component quotient
`S ⧸ PrimeSpectrum.connectedComponentsIdeal C` of a module-finite commutative `R`-algebra `S` is a
Henselian local ring. -/
theorem henselianLocalRing_quotient_connectedComponentsIdeal_of_finite (R S : Type*) [CommRing R]
    [HenselianLocalRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    [DiscreteTopology (ConnectedComponents (PrimeSpectrum S))]
    (C : ConnectedComponents (PrimeSpectrum S)) :
    HenselianLocalRing (S ⧸ PrimeSpectrum.connectedComponentsIdeal C) := by
  let SC := S ⧸ PrimeSpectrum.connectedComponentsIdeal C
  have : Module.Finite R SC := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ R (PrimeSpectrum.connectedComponentsIdeal C)).toLinearMap
    Ideal.Quotient.mk_surjective
  have : IsLocalRing SC := (isLocalRing_iff_connectedSpace_of_isIntegral R SC).mpr inferInstance
  exact of_isIntegral R SC

end ConnectedComponentDecomposition

section AlgEquivPi

/-- Canonical `R`-algebra isomorphism decomposing any commutative `R`-algebra `S` whose prime
spectrum has finitely many connected components into its connected-component quotients. -/
noncomputable def algEquivPiQuotientConnectedComponentsIdeal {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Finite (ConnectedComponents (PrimeSpectrum S))] :
    S ≃ₐ[R] ∀ C : ConnectedComponents (PrimeSpectrum S),
      S ⧸ PrimeSpectrum.connectedComponentsIdeal C :=
  AlgEquiv.ofCommutes (e := PrimeSpectrum.ringEquivPiQuotientConnectedComponentsIdeal)
    fun r ↦ _root_.funext fun C ↦ by
      rw [PrimeSpectrum.ringEquivPiQuotientConnectedComponentsIdeal_apply, Pi.algebraMap_apply]
      rfl

/-- Underlying ring equivalence of `algEquivPiQuotientConnectedComponentsIdeal`. -/
theorem algEquivPiQuotientConnectedComponentsIdeal_def {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Finite (ConnectedComponents (PrimeSpectrum S))] :
    (algEquivPiQuotientConnectedComponentsIdeal (R := R) (S := S)).toRingEquiv =
      PrimeSpectrum.ringEquivPiQuotientConnectedComponentsIdeal :=
  (rfl)

/-- Evaluation of `algEquivPiQuotientConnectedComponentsIdeal` at a connected component `C` is the
quotient projection modulo `PrimeSpectrum.connectedComponentsIdeal C`. -/
@[simp, grind =]
theorem algEquivPiQuotientConnectedComponentsIdeal_apply {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Finite (ConnectedComponents (PrimeSpectrum S))] (s : S)
    (C : ConnectedComponents (PrimeSpectrum S)) :
    algEquivPiQuotientConnectedComponentsIdeal (R := R) s C =
      Ideal.Quotient.mk (PrimeSpectrum.connectedComponentsIdeal C) s :=
  PrimeSpectrum.ringEquivPiQuotientConnectedComponentsIdeal_apply s C

/-- Inverse of `algEquivPiQuotientConnectedComponentsIdeal` on the diagonal tuple of quotient cosets
of `s`. -/
@[simp]
theorem algEquivPiQuotientConnectedComponentsIdeal_symm_mk {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Finite (ConnectedComponents (PrimeSpectrum S))] (s : S) :
    (algEquivPiQuotientConnectedComponentsIdeal (R := R) (S := S)).symm
      (fun C ↦ Ideal.Quotient.mk (PrimeSpectrum.connectedComponentsIdeal C) s) = s := by
  have h : (fun C ↦ Ideal.Quotient.mk (PrimeSpectrum.connectedComponentsIdeal C) s) =
      algEquivPiQuotientConnectedComponentsIdeal (R := R) s :=
    funext fun C ↦ (algEquivPiQuotientConnectedComponentsIdeal_apply (R := R) s C).symm
  rw [h, AlgEquiv.symm_apply_apply]

end AlgEquivPi

end TauCeti.HenselianLocalRing
