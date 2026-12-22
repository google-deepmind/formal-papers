module

public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Averaging
public import PaperLib.RepresentationTheory.SmoothAdmissible.HeckeAlgebra.Basic
public import TauCeti.RepresentationTheory.Irreducible

import Mathlib.RingTheory.Jacobson.Ring

/-!
# Compact-Open Averaging Bridge and the Spherical Hecke Equivalence

Over a field `k` of characteristic zero and a compact open subgroup `K ≤ G`, this module proves the
averaging bridge `[K g K] • v = d_K(g) • smoothAverage (ρ g v)` and deduces the Bernstein--Green
spherical Hecke equivalence: simplicity of `V^K` as a left `𝕋 (⊤ : Submonoid G) K.toSubgroup k`-
module, the isomorphism equivalence `V₁ ≃_G V₂ ↔ V₁^K ≃_{ℋ} V₂^K`, essential surjectivity onto
quotients by maximal left ideals and arbitrary simple left Hecke modules (unique up to
`G`-equivalence), and commutative Hecke multiplicity one (`finrank k V^K ≤ 1`) over algebraically
closed fields when the Hecke algebra is commutative and of finite type.

## Main declarations

* `Representation.coe_hecke_single_smul_eq_card_smul_smoothAverage`,
  `Representation.smoothAverage_apply_eq_inv_card_smul_hecke_single`: compact-open averaging bridge
  identifying double-coset Hecke operators with scaled `K`-averages.
* `Representation.isSimpleModule_hecke_invariants`,
  `Representation.nonempty_equiv_iff_nonempty_invariants_heckeLinearEquiv`,
  `Representation.equiv_of_invariants_heckeLinearEquiv`,
  `Representation.exists_maximal_subrepresentation_invariants_quotient`,
  `Representation.exists_smooth_irreducible_invariants_heckeLinearEquiv`: Bernstein--Green
  spherical Hecke equivalence between smooth irreducible representations with nonzero
  `K`-invariants and simple left Hecke modules.
* `Representation.finrank_invariants_eq_one_iff_nontrivial_of_hecke_mul_comm`,
  `Representation.finrank_invariants_le_one_of_hecke_mul_comm`: commutative Hecke multiplicity one
  over algebraically closed fields of characteristic zero.
* `Representation.exists_nontrivial_spherical_hecke_witness`: domain-authentic `[Nontrivial]`
  witness on `ℤˣ` over `ℚ`.
-/

public section

open scoped Pointwise HeckeCosetModule MonoidAlgebra

universe u v

namespace Representation

/-! ### Averaging bridge, spherical Hecke equivalence, and multiplicity one -/

section AveragingAndZornAux

private theorem sum_quotient_fiber {K₀ : Type*} [Group K₀] {N H : Subgroup K₀} [N.Normal]
    (hNH : N ≤ H) [Fintype (K₀ ⧸ N)] [Fintype (K₀ ⧸ H)]
    {V : Type*} [AddCommGroup V] (φ : K₀ → V)
    (hφ : ∀ (x : K₀) (h : H), φ (x * h.val) = φ x) :
    ∃ d : ℕ, 0 < d ∧ Fintype.card (K₀ ⧸ N) = Fintype.card (K₀ ⧸ H) * d ∧
      ∑ q : K₀ ⧸ N, φ q.out = d • ∑ i : K₀ ⧸ H, φ i.out := by
  classical
  let π : K₀ ⧸ N → K₀ ⧸ H := Quotient.map' id fun a b hab ↦
    QuotientGroup.leftRel_apply.mpr (hNH (QuotientGroup.leftRel_apply.mp hab))
  have hπ_mk : ∀ x : K₀, π (QuotientGroup.mk x) = QuotientGroup.mk x := fun _ ↦ rfl
  have hterm : ∀ q : K₀ ⧸ N, φ q.out = φ (π q).out := fun q ↦ by
    have hrel : (π q).out⁻¹ * q.out ∈ H := by
      rw [← QuotientGroup.eq]
      change QuotientGroup.mk (π q).out = π (QuotientGroup.mk q.out)
      rw [QuotientGroup.out_eq', QuotientGroup.out_eq']
    conv_lhs => rw [show q.out = (π q).out * ((π q).out⁻¹ * q.out) by simp]
    exact hφ (π q).out ⟨_, hrel⟩
  let M : Subgroup (K₀ ⧸ N) := H.map (QuotientGroup.mk' N)
  let _ : Fintype M := Fintype.ofFinite M
  have hcard : ∀ i : K₀ ⧸ H, Fintype.card {q : K₀ ⧸ N // π q = i} = Fintype.card M := fun i ↦ by
    let x₀ : K₀ := i.out
    have hx₀ : (QuotientGroup.mk x₀ : K₀ ⧸ H) = i := QuotientGroup.out_eq' i
    let q₀ : K₀ ⧸ N := QuotientGroup.mk x₀
    refine Fintype.card_congr
      { toFun := fun q ↦ ⟨q₀⁻¹ * q.val, ?_⟩
        invFun := fun m ↦ ⟨q₀ * m.val, ?_⟩
        left_inv := fun q ↦ Subtype.ext (mul_inv_cancel_left q₀ q.val)
        right_inv := fun m ↦ Subtype.ext (inv_mul_cancel_left q₀ m.val) }
    · let y : K₀ := q.val.out
      have hy_mk : (QuotientGroup.mk y : K₀ ⧸ N) = q.val := QuotientGroup.out_eq' q.val
      have hy : (QuotientGroup.mk y : K₀ ⧸ H) = QuotientGroup.mk x₀ := by
        rw [← hπ_mk y, hy_mk, q.property, hx₀]
      refine ⟨x₀⁻¹ * y, QuotientGroup.eq.mp hy.symm, ?_⟩
      simp only [QuotientGroup.mk'_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hy_mk, q₀]
    · rcases m with ⟨_, ⟨h, hh, rfl⟩⟩
      change π (q₀ * QuotientGroup.mk h) = i
      rw [← QuotientGroup.mk_mul, hπ_mk, ← hx₀, QuotientGroup.eq]
      have hEq : (x₀ * h)⁻¹ * x₀ = h⁻¹ := by
        simp only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact hEq ▸ H.inv_mem hh
  refine ⟨Fintype.card M, Fintype.card_pos, ?_, ?_⟩
  · have hsum_one := (Fintype.sum_fiberwise π (fun _ : K₀ ⧸ N ↦ (1 : ℕ))).symm
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard] using hsum_one
  · simp_rw [hterm]
    rw [(Fintype.sum_fiberwise π (fun q : K₀ ⧸ N ↦ φ (π q).out)).symm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconst : ∀ x : {q : K₀ ⧸ N // π q = i}, φ (π x.val).out = φ i.out :=
      fun x ↦ congrArg (fun j : K₀ ⧸ H ↦ φ j.out) x.property
    simp only [hconst, Finset.sum_const, Finset.card_univ, hcard]

private def subrepComap {k G V W : Type*} [Semiring k] [Monoid G] [AddCommMonoid V] [Module k V]
    [AddCommMonoid W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}
    (f : IntertwiningMap ρ σ) (U : Subrepresentation σ) : Subrepresentation ρ where
  toSubmodule := U.toSubmodule.comap f.toLinearMap
  apply_mem_toSubmodule g v hv := by
    change f (ρ g v) ∈ U.toSubmodule
    rw [IntertwiningMap.isIntertwining _ _ f g v]
    exact U.apply_mem_toSubmodule g hv

private def subrepMkQ {k G W : Type*} [CommRing k] [Monoid G] [AddCommGroup W] [Module k W]
    {ρ : Representation k G W} (N : Subrepresentation ρ) : IntertwiningMap ρ N.quotient :=
  ⟨N.toSubmodule.mkQ, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩

private theorem isIrreducible_quotient_of_isCoatom {k G W : Type*} [Field k] [Monoid G]
    [AddCommGroup W] [Module k W] {ρ : Representation k G W}
    {N : Subrepresentation ρ} (hN : IsCoatom N) : N.quotient.IsIrreducible := by
  rw [irreducible_iff_isSimpleModule_asModule]
  have hcoat : IsCoatom N.asSubmodule :=
    (OrderIso.isCoatom_iff Subrepresentation.subrepresentationSubmoduleOrderIso N).mpr hN
  have : IsSimpleModule k[G] (ρ.asModule ⧸ N.asSubmodule) :=
    isSimpleModule_iff_isCoatom.mpr hcoat
  let f : ρ.asModule →ₗ[k[G]] N.quotient.asModule :=
    IntertwiningMap.equivLinearMapAsModule ρ N.quotient (subrepMkQ N)
  have hf_surj : Function.Surjective f := fun y ↦ by
    obtain ⟨w, hw⟩ := N.toSubmodule.mkQ_surjective (N.quotient.asModuleEquiv y)
    exact ⟨ρ.asModuleEquiv.symm w, N.quotient.asModuleEquiv.injective hw⟩
  have hf_ker : LinearMap.ker f = N.asSubmodule := by
    ext x
    change N.toSubmodule.mkQ (ρ.asModuleEquiv x) = 0 ↔ x ∈ N.asSubmodule
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl
  exact IsSimpleModule.congr (hf_ker ▸ f.quotKerEquivOfSurjective hf_surj).symm

private theorem exists_isCoatom_submodule_ge_of_span_singleton_eq_top
    {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {x : M} (hx : Submodule.span R {x} = ⊤) (U₀ : Submodule R M) (hxU₀ : x ∉ U₀) :
    ∃ N : Submodule R M, U₀ ≤ N ∧ IsCoatom N := by
  let S : Set (Submodule R M) := {N | U₀ ≤ N ∧ x ∉ N}
  obtain ⟨N, hN⟩ := zorn_le₀ S fun c hcS hchain ↦ by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨U₀, ⟨le_rfl, hxU₀⟩, fun _ hz ↦ hz.elim⟩
    · refine ⟨sSup c, ⟨le_trans (hcS hne.some_mem).1 (le_sSup hne.some_mem), fun hxs ↦ ?_⟩,
        fun _ hz ↦ le_sSup hz⟩
      obtain ⟨N', hN'c, hxN'⟩ :=
        (Submodule.mem_sSup_of_directed hne hchain.directedOn).mp hxs
      exact (hcS hN'c).2 hxN'
  refine ⟨N, hN.prop.1, fun htop ↦ hN.prop.2 (htop ▸ Submodule.mem_top), fun L hNL ↦ ?_⟩
  by_contra hLtop
  have hxL : x ∈ L := by
    by_contra hxL; exact hNL.ne (hN.eq_of_le ⟨le_trans hN.prop.1 hNL.le, hxL⟩ hNL.le)
  exact hLtop (eq_top_iff.mpr (hx ▸ (Submodule.span_singleton_le_iff_mem x L).mpr hxL))

private theorem finrank_eq_one_of_simple_comm_finiteType
    {k A V : Type*} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
    [IsMulCommutative A] [Algebra.FiniteType k A]
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] [IsSimpleModule A V] :
    Module.finrank k V = 1 := by
  let Rc : CommRing A := { (inferInstance : Ring A) with mul_comm := mul_comm' }
  obtain ⟨I, hImax, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal (R := A) (M := V)
    |>.mp ‹IsSimpleModule A V›
  let _ : Field (A ⧸ I) := @Ideal.Quotient.field A Rc I hImax
  let π : A →ₐ[k] (A ⧸ I) := { toRingHom := Ideal.Quotient.mk I, commutes' := fun _ ↦ rfl }
  have : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective π Ideal.Quotient.mk_surjective
  have : Module.Finite k (A ⧸ I) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ I)
  have : FiniteDimensional k V := Module.Finite.equiv (e.restrictScalars k).symm
  exact IsSimpleModule.finrank_eq_one_of_isMulCommutative A V k

end AveragingAndZornAux

section SphericalEquivalence

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {k : Type v} [Field k] [CharZero k]

/-- Over a field `k` of characteristic zero and a compact open subgroup `K : OpenSubgroup G`, every
double-coset basis element `[K g K]` acts on `v ∈ V^K` of a smooth representation `ρ` by the
normalized compact-open average scaled by the left-coset degree
`Nat.card (DoubleCoset.DecompQuotient K.toSubgroup K.toSubgroup g)`. -/
theorem coe_hecke_single_smul_eq_card_smul_smoothAverage {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (hρ : ρ.IsSmooth) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    [IsHeckeTriple ⊤ K.toSubgroup K.toSubgroup] (g : G)
    (v : invariants (ρ.comp K.toSubgroup.subtype)) :
    ((HeckeCosetModule.single k
      (HeckeCoset.mk K.toSubgroup K.toSubgroup ⟨g, Submonoid.mem_top g⟩) 1 • v :
        invariants (ρ.comp K.toSubgroup.subtype)) : V) =
      (Nat.card (DoubleCoset.DecompQuotient K.toSubgroup K.toSubgroup g) : k) •
        smoothAverage ρ hρ K hK (ρ g v.val) := by
  classical
  let gΔ : (⊤ : Submonoid G) := ⟨g, Submonoid.mem_top g⟩
  let D : HeckeCoset (⊤ : Submonoid G) K.toSubgroup K.toSubgroup :=
    HeckeCoset.mk K.toSubgroup K.toSubgroup gΔ
  let H : Subgroup K.toSubgroup :=
    (ConjAct.toConjAct g • K.toSubgroup).subgroupOf K.toSubgroup
  have hopen_conj : IsOpen (((ConjAct.toConjAct g • K.toSubgroup : Subgroup G) : Set G)) := by
    have hset : (((ConjAct.toConjAct g • K.toSubgroup : Subgroup G) : Set G)) =
        (fun x : G ↦ g⁻¹ * x * g) ⁻¹' (K : Set G) := by
      ext x; change x ∈ ConjAct.toConjAct g • K.toSubgroup ↔ g⁻¹ * x * g ∈ K
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
        ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv]; rfl
    exact hset ▸ K.isOpen.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hHopen : IsOpen (H : Set K.toSubgroup) :=
    Subgroup.subgroupOf_isOpen K.toSubgroup _ hopen_conj
  let fH : Fintype (K.toSubgroup ⧸ H) :=
    Subgroup.fintypeOfIndexNeZero (IsHeckeTriple.commensurable_conjAct_right gΔ).1.relIndex_ne_zero
  let N : Subgroup K.toSubgroup := H.normalCore
  have hNopen : IsOpen (N : Set K.toSubgroup) :=
    isOpen_normalCore_of_isOpen_subgroup hK H hHopen
  have : N.FiniteIndex := finiteIndex_of_isOpen_subgroup hK N hNopen
  let _ : Fintype (K.toSubgroup ⧸ N) := Fintype.ofFinite (K.toSubgroup ⧸ N)
  have hfixH : ∀ h : H, ρ h.val.val (ρ g v.val) = ρ g v.val := fun h ↦ by
    have hconj : g⁻¹ * h.val.val * g ∈ K.toSubgroup := DoubleCoset.conj_mem_of_stabilizer g h
    have hEq : h.val.val * g = g * (g⁻¹ * h.val.val * g) := by rw [← mul_assoc, mul_inv_cancel_left]
    calc
      ρ h.val.val (ρ g v.val) = ρ (h.val.val * g) v.val := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ g (ρ (g⁻¹ * h.val.val * g) v.val) := by rw [hEq, map_mul, mul_apply_eq_comp]
      _ = ρ g v.val := congrArg (ρ g) (v.property ⟨_, hconj⟩)
  have hvN : ρ g v.val ∈ invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype) :=
    fun n ↦ hfixH ⟨n.val, H.normalCore_le n.property⟩
  obtain ⟨d, hd_pos, hcard_eq, hsum_eq⟩ :=
    @sum_quotient_fiber K.toSubgroup _ N H _ H.normalCore_le _ fH V _
      (fun x : K.toSubgroup ↦ ρ x.val (ρ g v.val)) fun x h ↦ by
        rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp, hfixH h]
  have havg_sum : ∀ q : K.toSubgroup ⧸ N,
      ((quotientToInvariants (ρ.comp K.toSubgroup.subtype) N q ⟨ρ g v.val, hvN⟩ :
        invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype)) : V) =
      ρ q.out.val (ρ g v.val) := fun q ↦ by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have hnat_card : Nat.card (DoubleCoset.DecompQuotient K.toSubgroup K.toSubgroup g) =
      @Fintype.card (K.toSubgroup ⧸ H) fH := @Nat.card_eq_fintype_card (K.toSubgroup ⧸ H) fH
  rw [hnat_card, smoothAverage_eq_of_fintype_quotient ρ hρ K hK N hvN]
  simp_rw [havg_sum]
  rw [hsum_eq, ← Nat.cast_smul_eq_nsmul k, smul_smul, smul_smul, hcard_eq, Nat.cast_mul]
  have hc_ne : (@Fintype.card (K.toSubgroup ⧸ H) fH : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero (K.toSubgroup ⧸ H) fH _)
  have hd_ne : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hscalar : (@Fintype.card (K.toSubgroup ⧸ H) fH : k) *
      ((@Fintype.card (K.toSubgroup ⧸ H) fH : k) * (d : k))⁻¹ * (d : k) = 1 := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul, inv_mul_cancel₀ hd_ne]
  rw [hscalar, one_smul]
  have horb : HeckeCoset.smulOrbit K.toSubgroup D.rep
      (1 : HeckeCoset (⊤ : Submonoid G) ⊥ K.toSubgroup).rep =
      HeckeCoset.smulOrbit K.toSubgroup gΔ ⟨1, Submonoid.mem_top 1⟩ :=
    (HeckeCoset.smulOrbit_congr_left _ (HeckeCoset.mk_rep D)).trans
      (HeckeCoset.smulOrbit_congr gΔ ((HeckeCoset.mk_rep _).trans HeckeCoset.one_bot_def))
  rw [coe_hecke_single_smul_invariants, one_smul, horb, HeckeCoset.smulOrbit_eq_image,
    Finset.sum_image (fun _ _ _ _ heq ↦ HeckeCoset.smulOrbit_map_injective gΔ _ heq)]
  have huniv : @Finset.univ (K.toSubgroup ⧸ H) _ = @Finset.univ (K.toSubgroup ⧸ H) fH :=
    congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  rw [huniv]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only
  have hrep := leftCosetHomEquiv_symm_single_mk ρ v ⟨1 * i.out.val * g, Submonoid.mem_top _⟩ 1
  simp only [leftCosetHomEquiv_symm_apply, Finsupp.linearCombination_single, one_smul] at hrep
  rw [hrep]
  change ρ (1 * i.out.val * g) v.val = _; rw [one_mul, map_mul, mul_apply_eq_comp]

/-- Reversed characteristic-zero averaging formula expressing `smoothAverage ρ hρ K hK (ρ g v)` as
a rational multiple of the double-coset Hecke action `[K g K] • v`. -/
theorem smoothAverage_apply_eq_inv_card_smul_hecke_single {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (hρ : ρ.IsSmooth) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    [IsHeckeTriple ⊤ K.toSubgroup K.toSubgroup] (g : G)
    (v : invariants (ρ.comp K.toSubgroup.subtype)) :
    (⟨smoothAverage ρ hρ K hK (ρ g v.val),
      smoothAverage_mem_invariants ρ hρ K hK (ρ g v.val)⟩ :
        invariants (ρ.comp K.toSubgroup.subtype)) =
      (Nat.card (DoubleCoset.DecompQuotient K.toSubgroup K.toSubgroup g) : k)⁻¹ •
        (HeckeCosetModule.single k
          (HeckeCoset.mk K.toSubgroup K.toSubgroup ⟨g, Submonoid.mem_top g⟩) 1 • v) := by
  apply Subtype.ext
  have hdeg : (HeckeCoset.mk K.toSubgroup K.toSubgroup ⟨g, Submonoid.mem_top g⟩).degree =
      Nat.card (DoubleCoset.DecompQuotient K.toSubgroup K.toSubgroup g) := by
    rw [HeckeCoset.degree_mk]; rfl
  have hc_pos : 0 < Nat.card (DoubleCoset.DecompQuotient K.toSubgroup K.toSubgroup g) :=
    hdeg ▸ HeckeCoset.degree_pos _
  have hc_ne : (Nat.card (DoubleCoset.DecompQuotient K.toSubgroup K.toSubgroup g) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr hc_pos.ne'
  rw [Submodule.coe_smul_of_tower,
    coe_hecke_single_smul_eq_card_smul_smoothAverage hρ K hK g v,
    smul_smul, inv_mul_cancel₀ hc_ne, one_smul]

private noncomputable def invariantsAvg {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (hρ : ρ.IsSmooth) (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    V →ₗ[k] invariants (ρ.comp K.toSubgroup.subtype) :=
  (smoothAverage ρ hρ K hK).codRestrict (invariants (ρ.comp K.toSubgroup.subtype))
    (smoothAverage_mem_invariants ρ hρ K hK)

private theorem invariantsAvg_asAlgebraHom_mem_hecke_submodule
    {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k G V} (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) [IsHeckeTriple ⊤ K.toSubgroup K.toSubgroup]
    (W : Submodule (𝕋 (⊤ : Submonoid G) K.toSubgroup k) (invariants (ρ.comp K.toSubgroup.subtype)))
    (r : k[G]) {w : invariants (ρ.comp K.toSubgroup.subtype)} (hw : w ∈ W) :
    invariantsAvg ρ hρ K hK (ρ.asAlgebraHom r w.val) ∈ W := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply, W.zero_mem]
  | add r₁ r₂ hr₁ hr₂ =>
    simpa only [map_add, LinearMap.add_apply] using W.add_mem hr₁ hr₂
  | single g c =>
    rw [asAlgebraHom_single, LinearMap.smul_apply, map_smul]
    change c • (⟨smoothAverage ρ hρ K hK (ρ g w.val), _⟩ :
      invariants (ρ.comp K.toSubgroup.subtype)) ∈ W
    rw [smoothAverage_apply_eq_inv_card_smul_hecke_single hρ K hK g w]
    exact Submodule.smul_of_tower_mem W c (Submodule.smul_of_tower_mem W _ (W.smul_mem _ hw))

/-- Simplicity of `K`-invariants: if `ρ` is a smooth irreducible `k`-linear representation of `G`
in characteristic zero and `K` is a compact open subgroup such that `V^K` is nontrivial, then `V^K`
is a simple left `𝕋 (⊤ : Submonoid G) K.toSubgroup k`-module. -/
theorem isSimpleModule_hecke_invariants {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (hρ : ρ.IsSmooth) [ρ.IsIrreducible] (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) [IsHeckeTriple ⊤ K.toSubgroup K.toSubgroup]
    [hV : Nontrivial (invariants (ρ.comp K.toSubgroup.subtype))] :
    IsSimpleModule (𝕋 (⊤ : Submonoid G) K.toSubgroup k)
      (invariants (ρ.comp K.toSubgroup.subtype)) := by
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨hV, fun w hw v ↦ ?_⟩
  have hw0 : (w : V) ≠ 0 := fun h0 ↦ hw (Subtype.ext h0)
  have hw_mod : ρ.asModuleEquiv.symm w.val ≠ 0 := fun h0 ↦
    hw0 (by simpa only [LinearEquiv.apply_symm_apply, map_zero] using congrArg ρ.asModuleEquiv h0)
  obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective k[G] hw_mod
    (ρ.asModuleEquiv.symm v.val)
  have hrv : ρ.asAlgebraHom r w.val = v.val := by
    simpa only [LinearMap.toSpanSingleton_apply, asModuleEquiv_map_smul,
      LinearEquiv.apply_symm_apply] using congrArg ρ.asModuleEquiv hr
  let W := LinearMap.range
    (LinearMap.toSpanSingleton (𝕋 (⊤ : Submonoid G) K.toSubgroup k)
      (invariants (ρ.comp K.toSubgroup.subtype)) w)
  have hmem := invariantsAvg_asAlgebraHom_mem_hecke_submodule hρ K hK W r ⟨1, one_smul _ w⟩
  have hv_eq : invariantsAvg ρ hρ K hK (ρ.asAlgebraHom r w.val) = v :=
    Subtype.ext (hrv.symm ▸ smoothAverage_eq_self_of_mem ρ hρ K hK v.property)
  rwa [hv_eq] at hmem

/-- Two smooth irreducible `k`-linear representations `ρ₁`, `ρ₂` in characteristic zero, where
`ρ₁` has nontrivial `K`-invariants for a compact open subgroup `K`, are `G`-equivariantly
equivalent if and only if their `K`-invariant spaces are isomorphic as left
`𝕋 (⊤ : Submonoid G) K.toSubgroup k`-modules. -/
theorem nonempty_equiv_iff_nonempty_invariants_heckeLinearEquiv {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module k V₁] [AddCommGroup V₂] [Module k V₂] {ρ₁ : Representation k G V₁}
    {ρ₂ : Representation k G V₂} (hρ₁ : ρ₁.IsSmooth) (hρ₂ : ρ₂.IsSmooth) [ρ₁.IsIrreducible]
    [ρ₂.IsIrreducible] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    [IsHeckeTriple ⊤ K.toSubgroup K.toSubgroup]
    [Nontrivial (invariants (ρ₁.comp K.toSubgroup.subtype))] :
    Nonempty (ρ₁.Equiv ρ₂) ↔
      Nonempty (invariants (ρ₁.comp K.toSubgroup.subtype) ≃ₗ[𝕋 (⊤ : Submonoid G) K.toSubgroup k]
        invariants (ρ₂.comp K.toSubgroup.subtype)) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨e.invariantsHeckeLinearEquiv (K := K.toSubgroup)⟩, fun ⟨φ⟩ ↦ ?_⟩
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : invariants (ρ₁.comp K.toSubgroup.subtype))
  set v₂ := φ v₁
  have hv₂ : v₂ ≠ 0 := fun h0 ↦ hv₁ (φ.injective (h0.trans (map_zero φ).symm))
  have hv₁_val : (v₁ : V₁) ≠ 0 := fun h0 ↦ hv₁ (Subtype.ext h0)
  have hv₂_val : (v₂ : V₂) ≠ 0 := fun h0 ↦ hv₂ (Subtype.ext h0)
  let σ := ρ₁.prod ρ₂
  have hσ : σ.IsSmooth := by have := hρ₁; have := hρ₂; infer_instance
  let z₀ : σ.asModule := σ.asModuleEquiv.symm (v₁.val, v₂.val)
  let U : Subrepresentation σ := Subrepresentation.ofSubmodule' (Submodule.span k[G] {z₀})
  have hz₀U : (v₁.val, v₂.val) ∈ U := Submodule.mem_span_singleton_self z₀
  have havg_alg : ∀ r : k[G],
      φ (invariantsAvg ρ₁ hρ₁ K hK (ρ₁.asAlgebraHom r v₁.val)) =
        invariantsAvg ρ₂ hρ₂ K hK (ρ₂.asAlgebraHom r v₂.val) := fun r ↦ by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | single g c =>
      let t : 𝕋 (⊤ : Submonoid G) K.toSubgroup k :=
        c • (Nat.card (DoubleCoset.DecompQuotient K.toSubgroup K.toSubgroup g) : k)⁻¹ •
          HeckeCosetModule.single k
            (HeckeCoset.mk K.toSubgroup K.toSubgroup ⟨g, Submonoid.mem_top g⟩) 1
      have h1 : invariantsAvg ρ₁ hρ₁ K hK (ρ₁.asAlgebraHom (MonoidAlgebra.single g c) v₁.val) =
          t • v₁ := by
        rw [asAlgebraHom_single, LinearMap.smul_apply, map_smul]
        exact (congrArg (c • ·)
          (smoothAverage_apply_eq_inv_card_smul_hecke_single hρ₁ K hK g v₁)).trans
          (by simp only [t, smul_assoc])
      have h2 : invariantsAvg ρ₂ hρ₂ K hK (ρ₂.asAlgebraHom (MonoidAlgebra.single g c) v₂.val) =
          t • v₂ := by
        rw [asAlgebraHom_single, LinearMap.smul_apply, map_smul]
        exact (congrArg (c • ·)
          (smoothAverage_apply_eq_inv_card_smul_hecke_single hρ₂ K hK g v₂)).trans
          (by simp only [t, smul_assoc])
      rw [h1, h2, map_smul]
  have havg_graph : ∀ u ∈ U, ∃ w : invariants (ρ₁.comp K.toSubgroup.subtype),
      smoothAverage σ hσ K hK u = (w.val, (φ w).val) := fun u hu ↦ by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (show σ.asModuleEquiv.symm u ∈ _ from hu)
    have hru : u = (ρ₁.asAlgebraHom r v₁.val, ρ₂.asAlgebraHom r v₂.val) := by
      have hr1 := congrArg σ.asModuleEquiv hr.symm
      rw [LinearEquiv.apply_symm_apply, asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply] at hr1
      exact hr1.trans (Prod.ext ((IntertwiningMap.fst k ρ₁ ρ₂).apply_asAlgebraHom r
          (v₁.val, v₂.val))
        ((IntertwiningMap.snd k ρ₁ ρ₂).apply_asAlgebraHom r (v₁.val, v₂.val)))
    refine ⟨invariantsAvg ρ₁ hρ₁ K hK (ρ₁.asAlgebraHom r v₁.val), Prod.ext ?_ ?_⟩
    · change (IntertwiningMap.fst k ρ₁ ρ₂) (smoothAverage σ hσ K hK u) = _
      rw [(IntertwiningMap.fst k ρ₁ ρ₂).map_smoothAverage hσ hρ₁ K hK u, hru]; rfl
    · change (IntertwiningMap.snd k ρ₁ ρ₂) (smoothAverage σ hσ K hK u) = _
      rw [(IntertwiningMap.snd k ρ₁ ρ₂).map_smoothAverage hσ hρ₂ K hK u, hru, havg_alg r]; rfl
  let pr₁ : IntertwiningMap U.toRepresentation ρ₁ := (IntertwiningMap.fst k ρ₁ ρ₂).comp U.subtype
  let pr₂ : IntertwiningMap U.toRepresentation ρ₂ := (IntertwiningMap.snd k ρ₁ ρ₂).comp U.subtype
  have hpr₁_ne : pr₁ ≠ 0 := fun h0 ↦ hv₁_val (by
    simpa only [pr₁, IntertwiningMap.comp_apply, Subrepresentation.coe_subtype,
      IntertwiningMap.fst_apply, IntertwiningMap.coe_zero, Pi.zero_apply] using
        DFunLike.congr_fun h0 ⟨(v₁.val, v₂.val), hz₀U⟩)
  have hpr₂_ne : pr₂ ≠ 0 := fun h0 ↦ hv₂_val (by
    simpa only [pr₂, IntertwiningMap.comp_apply, Subrepresentation.coe_subtype,
      IntertwiningMap.snd_apply, IntertwiningMap.coe_zero, Pi.zero_apply] using
        DFunLike.congr_fun h0 ⟨(v₁.val, v₂.val), hz₀U⟩)
  have hpr₁_surj : Function.Surjective pr₁ :=
    (IsIrreducible.surjective_or_eq_zero pr₁).resolve_right hpr₁_ne
  have hpr₁_inj : Function.Injective pr₁ := by
    have hbot : subrepComap (IntertwiningMap.inr k ρ₁ ρ₂) U = ⊥ :=
      (eq_bot_or_eq_top _).resolve_right fun htop ↦ by
        have h0v₂ : ((0 : V₁), v₂.val) ∈ U :=
          show v₂.val ∈ subrepComap (IntertwiningMap.inr k ρ₁ ρ₂) U from htop ▸ Submodule.mem_top
        have hinv0 : ((0 : V₁), v₂.val) ∈ invariants (σ.comp K.toSubgroup.subtype) :=
          fun x ↦ Prod.ext (map_zero (ρ₁ x.val)) (v₂.property x)
        obtain ⟨w, hw⟩ := havg_graph ((0 : V₁), v₂.val) h0v₂
        rw [smoothAverage_eq_self_of_mem σ hσ K hK hinv0] at hw
        have hw0 : w = 0 := Subtype.ext (Prod.mk.inj hw).1.symm
        exact hv₂_val (by rw [(Prod.mk.inj hw).2, hw0, map_zero, ZeroMemClass.coe_zero])
    rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ heq
    have hx : x₁ = x₂ := by
      simpa only [pr₁, IntertwiningMap.comp_apply, Subrepresentation.coe_subtype,
        IntertwiningMap.fst_apply] using heq
    subst hx
    have hsub : ((0 : V₁), y₁ - y₂) ∈ U.toSubmodule := by
      simpa only [Prod.mk_sub_mk, sub_self] using U.toSubmodule.sub_mem h₁ h₂
    have hy_mem : y₁ - y₂ ∈ subrepComap (IntertwiningMap.inr k ρ₁ ρ₂) U := hsub
    rw [hbot] at hy_mem
    exact Subtype.ext (Prod.ext rfl (sub_eq_zero.mp hy_mem))
  let e₁ := pr₁.ofBijective ⟨hpr₁_inj, hpr₁_surj⟩
  have : U.toRepresentation.IsIrreducible :=
    isIrreducible_of_linearEquiv e₁.symm.toLinearEquiv
      (fun g v ↦ IntertwiningMap.isIntertwining _ _ e₁.symm.toIntertwiningMap g v) inferInstance
  exact ⟨e₁.symm.trans (pr₂.ofBijective
    ((IsIrreducible.bijective_or_eq_zero pr₂).resolve_right hpr₂_ne))⟩

/-- Any isomorphism of left `𝕋 (⊤ : Submonoid G) K.toSubgroup k`-modules on `K`-invariants of
smooth irreducible representations in characteristic zero (with `V₁^K` nontrivial) lifts to a
representation equivalence. -/
theorem equiv_of_invariants_heckeLinearEquiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (hρ₁ : ρ₁.IsSmooth) (hρ₂ : ρ₂.IsSmooth) [ρ₁.IsIrreducible] [ρ₂.IsIrreducible]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) [IsHeckeTriple ⊤ K.toSubgroup K.toSubgroup]
    [Nontrivial (invariants (ρ₁.comp K.toSubgroup.subtype))]
    (φ : invariants (ρ₁.comp K.toSubgroup.subtype) ≃ₗ[𝕋 (⊤ : Submonoid G) K.toSubgroup k]
      invariants (ρ₂.comp K.toSubgroup.subtype)) : Nonempty (ρ₁.Equiv ρ₂) :=
  (nonempty_equiv_iff_nonempty_invariants_heckeLinearEquiv hρ₁ hρ₂ K hK).mpr ⟨φ⟩

/-- Essential surjectivity onto quotients by maximal left ideals: for every maximal left ideal
`𝔪` of `𝕋 (⊤ : Submonoid G) K.toSubgroup k` (`K` compact open, `char k = 0`), there exists a
maximal `G`-subrepresentation `M` of `leftCosetRep K.toSubgroup k` such that `M.quotient` is
smooth and irreducible and its `K`-invariant space is isomorphic to `(𝕋 ⊤ K k) ⧸ 𝔪` as a left
`𝕋 (⊤ : Submonoid G) K.toSubgroup k`-module. -/
theorem exists_maximal_subrepresentation_invariants_quotient (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) [IsHeckeTriple ⊤ K.toSubgroup K.toSubgroup]
    (𝔪 : Ideal (𝕋 (⊤ : Submonoid G) K.toSubgroup k)) [h𝔪 : 𝔪.IsMaximal] :
    ∃ M : Subrepresentation (leftCosetRep K.toSubgroup k),
      IsCoatom M ∧ M.quotient.IsSmooth ∧ M.quotient.IsIrreducible ∧
      Nonempty (invariants (M.quotient.comp K.toSubgroup.subtype)
        ≃ₗ[𝕋 (⊤ : Submonoid G) K.toSubgroup k]
          (𝕋 (⊤ : Submonoid G) K.toSubgroup k ⧸ 𝔪)) := by
  set ρ₀ := leftCosetRep K.toSubgroup k
  have hρ₀ : ρ₀.IsSmooth := isSmooth_leftCosetRep K k
  set eH := heckeEquivLeftCosetInvariants (G := G) (K := K.toSubgroup) (k := k)
  let I𝔪 : Submodule (𝕋 (⊤ : Submonoid G) K.toSubgroup k)
      (invariants (ρ₀.comp K.toSubgroup.subtype)) := Submodule.map eH.toLinearMap 𝔪
  have hcoat_𝔪 : IsCoatom (𝔪 : Submodule (𝕋 (⊤ : Submonoid G) K.toSubgroup k)
      (𝕋 (⊤ : Submonoid G) K.toSubgroup k)) := h𝔪.out
  have hcoat_I : IsCoatom I𝔪 :=
    (OrderIso.isCoatom_iff (Submodule.orderIsoMapComap eH) 𝔪).mpr hcoat_𝔪
  have h1_not_I : leftCosetSingleOneInvariant ∉ I𝔪 := fun hmem ↦ by
    rw [← heckeEquivLeftCosetInvariants_one] at hmem
    obtain ⟨a, ha, ha_eq⟩ := Submodule.mem_map.mp hmem
    exact hcoat_𝔪.1 (Ideal.eq_top_of_isUnit_mem 𝔪 (eH.injective ha_eq ▸ ha) isUnit_one)
  let S₀ : Set ρ₀.asModule :=
    (fun w : invariants (ρ₀.comp K.toSubgroup.subtype) ↦ ρ₀.asModuleEquiv.symm w.val) ''
        (I𝔪 : Set _)
  let U₀ : Submodule k[G] ρ₀.asModule := Submodule.span k[G] S₀
  let avgMod : ρ₀.asModule →ₗ[k] invariants (ρ₀.comp K.toSubgroup.subtype) :=
    (invariantsAvg ρ₀ hρ₀ K hK).comp ρ₀.asModuleEquiv.toLinearMap
  let P₀ : Submodule k[G] ρ₀.asModule :=
    { carrier := {x : ρ₀.asModule | ∀ r : k[G], avgMod (r • x) ∈ I𝔪}
      zero_mem' := fun r ↦ by simp only [smul_zero, map_zero, Submodule.zero_mem]
      add_mem' := fun {a b} ha hb r ↦ by
        simpa only [smul_add, map_add] using I𝔪.add_mem (ha r) (hb r)
      smul_mem' := fun c x hx r ↦ by simpa only [smul_smul] using hx (r * c) }
  have hU₀_le_P₀ : U₀ ≤ P₀ := by
    rw [Submodule.span_le]; rintro _ ⟨w, hw, rfl⟩ r
    change invariantsAvg ρ₀ hρ₀ K hK (ρ₀.asModuleEquiv (r • ρ₀.asModuleEquiv.symm w.val)) ∈ I𝔪
    rw [asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
    exact invariantsAvg_asAlgebraHom_mem_hecke_submodule hρ₀ K hK I𝔪 r hw
  let x₁ : ρ₀.asModule := ρ₀.asModuleEquiv.symm (Finsupp.single 1 1)
  have hx₁_not_U₀ : x₁ ∉ U₀ := fun hx₁ ↦ by
    have havg1 : avgMod x₁ ∈ I𝔪 := by simpa only [one_smul] using hU₀_le_P₀ hx₁ 1
    have heq1 : avgMod x₁ = leftCosetSingleOneInvariant := by
      apply Subtype.ext
      rw [coe_leftCosetSingleOneInvariant]
      change smoothAverage ρ₀ hρ₀ K hK (ρ₀.asModuleEquiv x₁) = Finsupp.single 1 1
      rw [LinearEquiv.apply_symm_apply, ← coe_leftCosetSingleOneInvariant]
      exact smoothAverage_eq_self_of_mem ρ₀ hρ₀ K hK leftCosetSingleOneInvariant.property
    exact h1_not_I (heq1 ▸ havg1)
  obtain ⟨N₀, hU₀N₀, hN₀_coat⟩ := exists_isCoatom_submodule_ge_of_span_singleton_eq_top
    (span_asModule_single_one_leftCosetRep K.toSubgroup k) U₀ hx₁_not_U₀
  let M : Subrepresentation ρ₀ := Subrepresentation.ofSubmodule' N₀
  have hM_coat : IsCoatom M :=
    (OrderIso.isCoatom_iff Subrepresentation.subrepresentationSubmoduleOrderIso.symm N₀).mpr
      hN₀_coat
  have hM_sm : M.quotient.IsSmooth :=
    hρ₀.of_surjective (subrepMkQ M) M.toSubmodule.mkQ_surjective
  have hM_irr : M.quotient.IsIrreducible := isIrreducible_quotient_of_isCoatom hM_coat
  let πH := (subrepMkQ M).invariantsHeckeLinearMap (K := K.toSubgroup)
  have hπH_surj : Function.Surjective πH := fun y ↦ by
    obtain ⟨x, hx⟩ := invariants_surjective_of_surjective (subrepMkQ M) hρ₀
      M.toSubmodule.mkQ_surjective K hK y
    refine ⟨x, Subtype.ext ?_⟩
    rw [IntertwiningMap.coe_invariantsHeckeLinearMap_apply]
    have hx' := congrArg Subtype.val hx
    rwa [IntertwiningMap.coe_invariantsMap_apply, IntertwiningMap.coe_res] at hx'
  have hI_le_ker : I𝔪 ≤ LinearMap.ker πH := fun w hw ↦ by
    rw [LinearMap.mem_ker]; apply Subtype.ext
    rw [IntertwiningMap.coe_invariantsHeckeLinearMap_apply]
    change M.toSubmodule.mkQ w.val = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hU₀N₀ (Submodule.subset_span ⟨w, hw, rfl⟩)
  have hker_ne_top : LinearMap.ker πH ≠ ⊤ := fun htop ↦ by
    have h1_ker : leftCosetSingleOneInvariant ∈ LinearMap.ker πH := htop ▸ Submodule.mem_top
    have hmk0 : M.toSubmodule.mkQ (Finsupp.single 1 1) = 0 := by
      have hval := congrArg Subtype.val h1_ker
      rwa [IntertwiningMap.coe_invariantsHeckeLinearMap_apply,
        coe_leftCosetSingleOneInvariant] at hval
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk0
    exact hM_coat.1 (eq_top_of_single_one_mem_subrepresentation hmk0)
  have hker_eq_I : LinearMap.ker πH = I𝔪 :=
    (hcoat_I.le_iff.mp hI_le_ker).resolve_left hker_ne_top
  let fH := πH.comp eH.toLinearMap
  have hfH_surj : Function.Surjective fH := hπH_surj.comp eH.surjective
  have hfH_ker : LinearMap.ker fH = 𝔪 := by
    rw [LinearMap.ker_comp, hker_eq_I]; exact Submodule.comap_map_eq_of_injective eH.injective 𝔪
  exact ⟨M, hM_coat, hM_sm, hM_irr,
    ⟨(hfH_ker ▸ fH.quotKerEquivOfSurjective hfH_surj).symm⟩⟩

/-- Essential surjectivity and uniqueness on simple Hecke modules: for every simple left
`𝕋 (⊤ : Submonoid G) K.toSubgroup k`-module `S` (`K` compact open, `char k = 0`), there exists a
smooth irreducible `k`-linear representation `(ρ, V)` of `G` (in the same universe as `k[G / K]`)
whose `K`-invariant space is isomorphic to `S` as a left Hecke module, and any other smooth
irreducible representation `(ρ', V')` whose `K`-invariants are Hecke-isomorphic to `S` is
`G`-equivariantly equivalent to `ρ`. -/
theorem exists_smooth_irreducible_invariants_heckeLinearEquiv (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) [IsHeckeTriple ⊤ K.toSubgroup K.toSubgroup] (S : Type*)
    [AddCommGroup S] [Module (𝕋 ⊤ K.toSubgroup k) S] [IsSimpleModule (𝕋 ⊤ K.toSubgroup k) S] :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module k V) (ρ : Representation k G V),
      ρ.IsSmooth ∧ ρ.IsIrreducible ∧
      Nonempty (invariants (ρ.comp K.toSubgroup.subtype)
        ≃ₗ[𝕋 (⊤ : Submonoid G) K.toSubgroup k] S) ∧
      ∀ {V' : Type*} [AddCommGroup V'] [Module k V'] {ρ' : Representation k G V'},
        ρ'.IsSmooth → [ρ'.IsIrreducible] →
        Nonempty (invariants (ρ'.comp K.toSubgroup.subtype)
          ≃ₗ[𝕋 (⊤ : Submonoid G) K.toSubgroup k] S) →
        Nonempty (ρ.Equiv ρ') := by
  obtain ⟨𝔪, h𝔪_max, ⟨eS⟩⟩ :=
    (isSimpleModule_iff_quot_maximal (R := 𝕋 (⊤ : Submonoid G) K.toSubgroup k) (M := S)).mp ‹_›
  obtain ⟨M, _, hM_sm, hM_irr, ⟨eM⟩⟩ :=
    exists_maximal_subrepresentation_invariants_quotient K hK 𝔪
  have : Nontrivial S := IsSimpleModule.nontrivial (𝕋 (⊤ : Submonoid G) K.toSubgroup k) S
  let φ₀ := eM.trans eS.symm
  refine ⟨LeftCosetModule (⊤ : Submonoid G) K.toSubgroup k ⧸ M.toSubmodule,
    inferInstance, inferInstance, M.quotient, hM_sm, hM_irr, ⟨φ₀⟩, ?_⟩
  intro V' _ _ ρ' hρ' _ ⟨φ'⟩
  have : M.quotient.IsIrreducible := hM_irr
  have : Nontrivial (invariants (M.quotient.comp K.toSubgroup.subtype)) := φ₀.toEquiv.nontrivial
  exact equiv_of_invariants_heckeLinearEquiv hM_sm hρ' K hK (φ₀.trans φ'.symm)

/-- Commutative Hecke multiplicity one (iff characterization): over an algebraically closed field
`k` of characteristic zero, if `K` is a compact open subgroup of `G` such that
`𝕋 (⊤ : Submonoid G) K.toSubgroup k` is commutative and finitely generated as a `k`-algebra, then
for every smooth irreducible `k`-linear representation `(ρ, V)`,
`Module.finrank k (invariants (ρ.comp K.toSubgroup.subtype)) = 1` iff `V^K` is nontrivial. -/
theorem finrank_invariants_eq_one_iff_nontrivial_of_hecke_mul_comm [IsAlgClosed k]
    {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k G V} (hρ : ρ.IsSmooth)
    [ρ.IsIrreducible] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    [IsHeckeTriple ⊤ K.toSubgroup K.toSubgroup] [IsMulCommutative (𝕋 ⊤ K.toSubgroup k)]
    [Algebra.FiniteType k (𝕋 ⊤ K.toSubgroup k)] :
    Module.finrank k (invariants (ρ.comp K.toSubgroup.subtype)) = 1 ↔
      Nontrivial (invariants (ρ.comp K.toSubgroup.subtype)) := by
  refine ⟨fun h ↦ ?_, fun hV ↦ ?_⟩
  · by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
    exact zero_ne_one (Module.finrank_zero_of_subsingleton.symm.trans h)
  · have : IsSimpleModule (𝕋 (⊤ : Submonoid G) K.toSubgroup k)
        (invariants (ρ.comp K.toSubgroup.subtype)) := isSimpleModule_hecke_invariants hρ K hK
    exact finrank_eq_one_of_simple_comm_finiteType
      (k := k) (A := 𝕋 (⊤ : Submonoid G) K.toSubgroup k)
      (V := invariants (ρ.comp K.toSubgroup.subtype))

/-- Commutative Hecke multiplicity one (inequality form): under the hypotheses of
`finrank_invariants_eq_one_iff_nontrivial_of_hecke_mul_comm`, every smooth irreducible `k`-linear
representation `(ρ, V)` satisfies
`Module.finrank k (invariants (ρ.comp K.toSubgroup.subtype)) ≤ 1`. -/
theorem finrank_invariants_le_one_of_hecke_mul_comm [IsAlgClosed k]
    {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k G V} (hρ : ρ.IsSmooth)
    [ρ.IsIrreducible] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    [IsHeckeTriple ⊤ K.toSubgroup K.toSubgroup] [IsMulCommutative (𝕋 ⊤ K.toSubgroup k)]
    [Algebra.FiniteType k (𝕋 ⊤ K.toSubgroup k)] :
    Module.finrank k (invariants (ρ.comp K.toSubgroup.subtype)) ≤ 1 := by
  by_cases hV : Nontrivial (invariants (ρ.comp K.toSubgroup.subtype))
  · exact le_of_eq ((finrank_invariants_eq_one_iff_nontrivial_of_hecke_mul_comm hρ K hK).mpr hV)
  · rw [not_nontrivial_iff_subsingleton] at hV; simp [Module.finrank_zero_of_subsingleton]

end SphericalEquivalence

/-! ### Non-vacuity witness -/

section NonVacuityWitness

private def intUnitsSignRep : Representation ℚ ℤˣ ℚ where
  toFun u := ((u : ℤ) : ℚ) • (1 : ℚ →ₗ[ℚ] ℚ)
  map_one' := by ext; simp
  map_mul' u v := by ext; simp [mul_comm]

/-- Domain-authentic `[Nontrivial]` witness on the discrete group `ℤˣ` over `ℚ`:
(1) for the compact open subgroup `K₀ = ⊥`, the Hecke algebra `𝕋 (⊤ : Submonoid ℤˣ) ⊥ ℚ` and the
    equivariant endomorphism algebra of `leftCosetRep ⊥ ℚ` are `[Nontrivial]`;
(2) the sign representation `intUnitsSignRep` on `ℚ` is smooth, irreducible, not equivalent to the
    trivial representation, has `[Nontrivial]` `K₀`-invariants (forming a simple Hecke module), and
    has trivial (`¬ Nontrivial`) invariants under the compact open subgroup `K₁ = ⊤`. -/
theorem exists_nontrivial_spherical_hecke_witness :
    ∃ (K₀ K₁ : OpenSubgroup ℤˣ) (hK₀ : IsCompact (K₀ : Set ℤˣ)) (_ : IsCompact (K₁ : Set ℤˣ))
      (ρ : Representation ℚ ℤˣ ℚ),
      let _ : IsHeckeTriple (⊤ : Submonoid ℤˣ) K₀.toSubgroup K₀.toSubgroup :=
        OpenSubgroup.isHeckeTriple_top K₀ hK₀
      Nontrivial (𝕋 (⊤ : Submonoid ℤˣ) K₀.toSubgroup ℚ) ∧
      Nontrivial (IntertwiningMap (leftCosetRep K₀.toSubgroup ℚ) (leftCosetRep K₀.toSubgroup ℚ)) ∧
      ρ.IsSmooth ∧ ρ.IsIrreducible ∧
      Nontrivial (invariants (ρ.comp K₀.toSubgroup.subtype)) ∧
      ¬ Nontrivial (invariants (ρ.comp K₁.toSubgroup.subtype)) ∧
      IsEmpty (ρ.Equiv (Representation.trivial ℚ ℤˣ ℚ)) := by
  let K₀ : OpenSubgroup ℤˣ := ⟨⊥, isOpen_discrete _⟩
  let K₁ : OpenSubgroup ℤˣ := ⊤
  have hK₀ : IsCompact (K₀ : Set ℤˣ) := (Set.toFinite _).isCompact
  have hK₁ : IsCompact (K₁ : Set ℤˣ) := (Set.toFinite _).isCompact
  let _ : IsHeckeTriple (⊤ : Submonoid ℤˣ) K₀.toSubgroup K₀.toSubgroup :=
    OpenSubgroup.isHeckeTriple_top K₀ hK₀
  have hEnd :
      Nontrivial (IntertwiningMap (leftCosetRep K₀.toSubgroup ℚ) (leftCosetRep K₀.toSubgroup ℚ)) :=
    ⟨0, IntertwiningMap.id _, fun h0 ↦ one_ne_zero (α := ℚ) <| by
      have h1 := DFunLike.congr_fun h0 (Finsupp.single 1 1)
      simpa using congrArg (fun f : LeftCosetModule _ _ ℚ ↦ f 1) h1⟩
  have hHecke : Nontrivial (𝕋 (⊤ : Submonoid ℤˣ) K₀.toSubgroup ℚ) := by
    have _ : Nontrivial (𝕋 (⊤ : Submonoid ℤˣ) K₀.toSubgroup ℚ)ᵐᵒᵖ :=
      (heckeOpAlgEquivEnd (G := ℤˣ) (K := K₀.toSubgroup) (k := ℚ)).toEquiv.nontrivial
    exact MulOpposite.opEquiv.nontrivial
  refine ⟨K₀, K₁, hK₀, hK₁, intUnitsSignRep, hHecke, hEnd,
    inferInstance,
    isIrreducible_of_finrank_eq_one intUnitsSignRep (Module.finrank_self ℚ), ?_, ?_, ?_⟩
  · refine ⟨0, ⟨1, fun x ↦ ?_⟩, fun h0 ↦ zero_ne_one (congrArg Subtype.val h0)⟩
    have hx1 : x.val = 1 := Subgroup.mem_bot.mp x.property
    change (((x.val : ℤˣ) : ℤ) : ℚ) * (1 : ℚ) = 1
    rw [hx1]; norm_num
  · have hzero : ∀ z : ℚ, -z = z → z = 0 := fun z hz ↦
      (mul_eq_zero.mp (show (2 : ℚ) * z = 0 by
        calc (2 : ℚ) * z = z - (-z) := by ring
          _ = 0 := by rw [hz, sub_self])).resolve_left (by norm_num)
    have hact : ∀ z : ℚ, intUnitsSignRep (-1 : ℤˣ) z = -z := fun z ↦ by
      change (((-1 : ℤˣ) : ℤ) : ℚ) * z = -z; norm_num
    rw [not_nontrivial_iff_subsingleton]
    refine Subsingleton.intro fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_
    exact (hzero x ((hact x).symm.trans (hx ⟨-1, Subgroup.mem_top _⟩))).trans
      (hzero y ((hact y).symm.trans (hy ⟨-1, Subgroup.mem_top _⟩))).symm
  · refine ⟨fun e ↦ ?_⟩
    have he := IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (-1 : ℤˣ) 1
    have hact : intUnitsSignRep (-1 : ℤˣ) 1 = -1 := by
      change (((-1 : ℤˣ) : ℤ) : ℚ) * (1 : ℚ) = -1; norm_num
    rw [hact, map_neg] at he; change -(e 1) = e 1 at he
    have he0 : e 1 = 0 := (mul_eq_zero.mp (show (2 : ℚ) * e 1 = 0 by
      calc (2 : ℚ) * e 1 = e 1 - (-(e 1)) := by ring
        _ = 0 := by rw [he, sub_self])).resolve_left (by norm_num)
    exact one_ne_zero (e.injective (he0.trans (map_zero e).symm))

end NonVacuityWitness

end Representation
