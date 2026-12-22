module

public import PaperLib.LinearAlgebra.Projectivization.Frame
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import PaperLib.LinearAlgebra.QuadraticForm.Similitude
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Decomposition

import TauCeti.LinearAlgebra.QuadraticForm.Witt.Extension

/-!
# Projective Quadrics, Polar Orthogonality, Witt Transitivity, and Elliptic Affine Charts

This module develops coordinate-free projective quadric geometry over arbitrary fields on top of
`PaperLib.LinearAlgebra.Projectivization.{Subspace,Frame}`,
`PaperLib.LinearAlgebra.QuadraticForm.Similitude`, and `TauCeti.LinearAlgebra.QuadraticForm`:

1. **Projective quadrics, polar orthogonality, similitude action, and Witt transitivity**:
   `Projectivization.projectiveQuadric`, `Projectivization.ArePolarOrthogonal`, the exact
   collinearity–orthogonality equivalence
   `Projectivization.joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal`, projective action
   `Projectivization.goProjMap` of `QuadraticMap.generalOrthogonalGroup Q`, and Witt transitivity
   `Projectivization.exists_mem_generalOrthogonalGroup_goProjMap_eq` on `projectiveQuadric Q` when
   `2` is invertible.
2. **Canonical elliptic quadric forms and characteristic-free affine chart**:
   `Projectivization.anisoBinaryForm`, `Projectivization.ellipticFourForm`, and
   `Projectivization.ellipticSixForm`, their anisotropy, nondegeneracy, polar Gram determinant,
   Witt index `2` / anisotropic rank `2` classification in `TauCeti.RegularFormClass`, and the
   characteristic-free affine chart `Projectivization.pInfty` /
   `Projectivization.affineQuadricPoint` with orthogonality-difference equivalence.
3. **Concrete witnesses**: positive and negative membership and polar-orthogonality witnesses on
   `ellipticSixForm 2 0` over `ℚ`.

## Main declarations

- `Projectivization.projectiveQuadric`, `Projectivization.ArePolarOrthogonal`,
  `Projectivization.joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal`,
  `Projectivization.goProjMap`, `Projectivization.exists_mem_generalOrthogonalGroup_goProjMap_eq`.
- `Projectivization.anisoBinaryForm`, `Projectivization.ellipticFourForm`,
  `Projectivization.ellipticSixForm`, `Projectivization.anisotropic_anisoBinaryForm_of_irreducible`,
  `Projectivization.nondegenerate_ellipticFourForm`,
  `Projectivization.nondegenerate_ellipticSixForm`,
  `Projectivization.det_toMatrix_polarBilin_ellipticSixForm`,
  `Projectivization.det_toMatrix_associated_ellipticSixForm_zero`,
  `Projectivization.wittIndex_formClass_ellipticSixForm`,
  `Projectivization.rank_anisotropicPart_formClass_ellipticSixForm`,
  `Projectivization.pInfty`, `Projectivization.affineQuadricPoint`,
  `Projectivization.mem_projectiveQuadric_not_arePolarOrthogonal_pInfty_iff`,
  `Projectivization.arePolarOrthogonal_affineQuadricPoint_iff`.

## References

* Marta Messia, Ferdinando Zullo, *Non-additive symmetric rank-metric codes*, arXiv:2610.18061
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization Matrix
open Polynomial

namespace Projectivization

/-! ### 1. Projective quadrics, polar orthogonality, similitude action, and Witt transitivity -/

section QuadricBasic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The projective quadric determined by a quadratic form `Q : QuadraticForm K V`: the set of
projective points whose underlying one-dimensional subspaces are totally isotropic for `Q`. -/
def projectiveQuadric (Q : QuadraticForm K V) : Set (ℙ K V) :=
  {p | ∀ v ∈ p.submodule, Q v = 0}

/-- Definitional unfolding of `Projectivization.projectiveQuadric`. -/
theorem projectiveQuadric_def (Q : QuadraticForm K V) :
    projectiveQuadric Q = {p | ∀ v ∈ p.submodule, Q v = 0} := rfl

/-- Membership in `projectiveQuadric Q` means `Q` vanishes on every vector in `p.submodule`. -/
@[grind =]
theorem mem_projectiveQuadric_iff {Q : QuadraticForm K V} {p : ℙ K V} :
    p ∈ projectiveQuadric Q ↔ ∀ v ∈ p.submodule, Q v = 0 := Iff.rfl

/-- Homogeneous-representative criterion for membership in `projectiveQuadric Q`. -/
theorem mk_mem_projectiveQuadric_iff {Q : QuadraticForm K V} {v : V} (hv : v ≠ 0) :
    mk K v hv ∈ projectiveQuadric Q ↔ Q v = 0 := by
  simp only [mem_projectiveQuadric_iff, submodule_mk, Submodule.mem_span_singleton,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun h ↦ by simpa using h 1, fun h c ↦ ?_⟩
  rw [QuadraticMap.map_smul, h, smul_zero]

/-- Representative criterion for membership in `projectiveQuadric Q`. -/
theorem mem_projectiveQuadric_iff_rep {Q : QuadraticForm K V} {p : ℙ K V} :
    p ∈ projectiveQuadric Q ↔ Q p.rep = 0 := by
  conv_lhs => rw [← p.mk_rep]
  exact mk_mem_projectiveQuadric_iff p.rep_ne_zero

/-- Two projective points `p, r : ℙ K V` are *polar-orthogonal* with respect to `Q` if the polar
form `QuadraticMap.polar Q` vanishes identically on `p.submodule × r.submodule`. -/
def ArePolarOrthogonal (Q : QuadraticForm K V) (p r : ℙ K V) : Prop :=
  ∀ u ∈ p.submodule, ∀ v ∈ r.submodule, QuadraticMap.polar Q u v = 0

/-- Definitional unfolding of `Projectivization.ArePolarOrthogonal`. -/
theorem arePolarOrthogonal_def (Q : QuadraticForm K V) (p r : ℙ K V) :
    ArePolarOrthogonal Q p r =
      (∀ u ∈ p.submodule, ∀ v ∈ r.submodule, QuadraticMap.polar Q u v = 0) := rfl

/-- Pointwise characterization of `Projectivization.ArePolarOrthogonal`. -/
@[grind =]
theorem arePolarOrthogonal_iff {Q : QuadraticForm K V} {p r : ℙ K V} :
    ArePolarOrthogonal Q p r ↔
      ∀ u ∈ p.submodule, ∀ v ∈ r.submodule, QuadraticMap.polar Q u v = 0 := Iff.rfl

/-- Homogeneous-representative criterion for `ArePolarOrthogonal`. -/
theorem arePolarOrthogonal_mk_iff {Q : QuadraticForm K V} {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    ArePolarOrthogonal Q (mk K u hu) (mk K v hv) ↔ QuadraticMap.polar Q u v = 0 := by
  simp only [arePolarOrthogonal_iff, submodule_mk, Submodule.mem_span_singleton,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun h ↦ by simpa using h 1 1, fun h a b ↦ ?_⟩
  rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, h, smul_zero, smul_zero]

/-- Representative criterion for `ArePolarOrthogonal`. -/
theorem arePolarOrthogonal_iff_rep {Q : QuadraticForm K V} {p r : ℙ K V} :
    ArePolarOrthogonal Q p r ↔ QuadraticMap.polar Q p.rep r.rep = 0 := by
  conv_lhs => rw [← p.mk_rep, ← r.mk_rep]
  exact arePolarOrthogonal_mk_iff p.rep_ne_zero r.rep_ne_zero

/-- Symmetry of polar orthogonality on projective points. -/
theorem arePolarOrthogonal_symm {Q : QuadraticForm K V} {p r : ℙ K V}
    (h : ArePolarOrthogonal Q p r) : ArePolarOrthogonal Q r p :=
  fun v hv u hu ↦ by rw [QuadraticMap.polar_comm]; exact h u hu v hv

/-- Polar orthogonality is symmetric as a binary relation. -/
theorem arePolarOrthogonal_comm {Q : QuadraticForm K V} {p r : ℙ K V} :
    ArePolarOrthogonal Q p r ↔ ArePolarOrthogonal Q r p :=
  ⟨arePolarOrthogonal_symm, arePolarOrthogonal_symm⟩

/-- Every point on `projectiveQuadric Q` is polar-orthogonal to itself. -/
theorem arePolarOrthogonal_self_of_mem_projectiveQuadric {Q : QuadraticForm K V} {p : ℙ K V}
    (hp : p ∈ projectiveQuadric Q) : ArePolarOrthogonal Q p p := by
  rw [arePolarOrthogonal_iff_rep, QuadraticMap.polar_self,
    mem_projectiveQuadric_iff_rep.mp hp, smul_zero]

/-- For two points `p, r ∈ projectiveQuadric Q` (distinct or equal), the projective join
`joinLine p r` lies in `projectiveQuadric Q` if and only if `p` and `r` are polar-orthogonal. -/
theorem joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal {Q : QuadraticForm K V}
    {p r : ℙ K V} (hp : p ∈ projectiveQuadric Q) (hr : r ∈ projectiveQuadric Q) :
    (joinLine p r : Set (ℙ K V)) ⊆ projectiveQuadric Q ↔ ArePolarOrthogonal Q p r := by
  induction p using ind with | h u hu =>
  induction r using ind with | h v hv =>
  have hQu : Q u = 0 := (mk_mem_projectiveQuadric_iff hu).mp hp
  have hQv : Q v = 0 := (mk_mem_projectiveQuadric_iff hv).mp hr
  rw [arePolarOrthogonal_mk_iff hu hv]
  refine ⟨fun hsub ↦ ?_, fun hpol q hq ↦ ?_⟩
  · by_cases huv : u + v = 0
    · have hv_eq : v = -u := eq_neg_of_add_eq_zero_right huv
      rw [hv_eq, QuadraticMap.polar_neg_right, QuadraticMap.polar_self, hQu, smul_zero, neg_zero]
    · have hmem : mk K (u + v) huv ∈ joinLine (mk K u hu) (mk K v hv) := by
        rw [← Subspace.mem_submodule_iff _ huv, submodule_joinLine, submodule_mk, submodule_mk]
        exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self u)
          (Submodule.mem_span_singleton_self v)
      have hQsum : Q (u + v) = 0 := (mk_mem_projectiveQuadric_iff huv).mp (hsub hmem)
      simp [QuadraticMap.polar, hQsum, hQu, hQv]
  · induction q using ind with | h w hw =>
    obtain ⟨ua, hua, vb, hvb, rfl⟩ := Submodule.mem_sup.mp <| by
      simpa only [submodule_joinLine, submodule_mk] using (Subspace.mem_submodule_iff _ hw).mpr hq
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hua
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hvb
    rw [mk_mem_projectiveQuadric_iff hw, QuadraticMap.map_add Q, QuadraticMap.map_smul,
      QuadraticMap.map_smul, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      hQu, hQv, hpol]
    simp

end QuadricBasic

section SimilitudeAction

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A unit-multiplier linear-equivalence similitude preserves and reflects membership in the
projective quadric. -/
theorem mapEquiv_mem_projectiveQuadric_iff_of_isSimilitudeWith {Q₁ : QuadraticForm K V}
    {Q₂ : QuadraticForm K W} {e : V ≃ₗ[K] W} {u : Kˣ}
    (he : QuadraticMap.IsSimilitudeWith Q₁ Q₂ (u : K) e.toLinearMap) (p : ℙ K V) :
    mapEquiv e p ∈ projectiveQuadric Q₂ ↔ p ∈ projectiveQuadric Q₁ := by
  induction p using ind with | h v hv =>
  rw [mapEquiv_mk, mk_mem_projectiveQuadric_iff, mk_mem_projectiveQuadric_iff, he.apply_equiv,
    smul_eq_mul, mul_eq_zero, or_iff_right u.ne_zero]

/-- A unit-multiplier linear-equivalence similitude preserves and reflects polar orthogonality. -/
theorem arePolarOrthogonal_mapEquiv_iff_of_isSimilitudeWith {Q₁ : QuadraticForm K V}
    {Q₂ : QuadraticForm K W} {e : V ≃ₗ[K] W} {u : Kˣ}
    (he : QuadraticMap.IsSimilitudeWith Q₁ Q₂ (u : K) e.toLinearMap) (p r : ℙ K V) :
    ArePolarOrthogonal Q₂ (mapEquiv e p) (mapEquiv e r) ↔ ArePolarOrthogonal Q₁ p r := by
  induction p using ind with | h x hx =>
  induction r using ind with | h y hy =>
  rw [mapEquiv_mk, mapEquiv_mk, arePolarOrthogonal_mk_iff, arePolarOrthogonal_mk_iff]
  have hpol := he.polar_apply x y
  simp only [LinearEquiv.coe_toLinearMap, smul_eq_mul] at hpol
  rw [hpol, mul_eq_zero, or_iff_right u.ne_zero]

/-- The projective equivalence `ℙ K V ≃ ℙ K V` induced by an element `g` of the general orthogonal
group `QuadraticMap.generalOrthogonalGroup Q`. -/
def goProjMap {Q : QuadraticForm K V} (g : QuadraticMap.generalOrthogonalGroup Q) :
    ℙ K V ≃ ℙ K V :=
  mapEquiv g.val.1

/-- Definitional unfolding of `Projectivization.goProjMap`. -/
theorem goProjMap_def {Q : QuadraticForm K V} (g : QuadraticMap.generalOrthogonalGroup Q) :
    goProjMap g = mapEquiv g.val.1 := rfl

/-- Evaluating `goProjMap g` agrees with `mapEquiv g.1.1`. -/
@[grind =]
theorem goProjMap_apply {Q : QuadraticForm K V} (g : QuadraticMap.generalOrthogonalGroup Q)
    (p : ℙ K V) : goProjMap g p = mapEquiv g.val.1 p := rfl

/-- Evaluating `goProjMap g` on a homogeneous point `mk K v hv`. -/
theorem goProjMap_mk {Q : QuadraticForm K V} (g : QuadraticMap.generalOrthogonalGroup Q)
    (v : V) (hv : v ≠ 0) :
    goProjMap g (mk K v hv) = mk K (g.val.1 v) (map_zero g.val.1 ▸ g.val.1.injective.ne hv) := rfl

/-- The identity element of `GO(Q)` acts as the identity on `ℙ K V`. -/
@[simp]
theorem goProjMap_one {Q : QuadraticForm K V} :
    goProjMap (1 : QuadraticMap.generalOrthogonalGroup Q) = Equiv.refl (ℙ K V) :=
  mapEquiv_refl

/-- The inverse of `goProjMap g` is `goProjMap g⁻¹`. -/
@[simp]
theorem goProjMap_symm {Q : QuadraticForm K V} (g : QuadraticMap.generalOrthogonalGroup Q) :
    (goProjMap g).symm = goProjMap g⁻¹ := rfl

/-- Composition law for `goProjMap` under group multiplication in `GO(Q)`. -/
theorem goProjMap_mul {Q : QuadraticForm K V} (g₁ g₂ : QuadraticMap.generalOrthogonalGroup Q)
    (p : ℙ K V) : goProjMap (g₁ * g₂) p = goProjMap g₁ (goProjMap g₂ p) := by
  induction p using ind with | h v hv => rfl

/-- Every element of `GO(Q)` preserves and reflects membership in `projectiveQuadric Q`. -/
@[simp]
theorem goProjMap_mem_projectiveQuadric_iff {Q : QuadraticForm K V}
    (g : QuadraticMap.generalOrthogonalGroup Q) (p : ℙ K V) :
    goProjMap g p ∈ projectiveQuadric Q ↔ p ∈ projectiveQuadric Q :=
  mapEquiv_mem_projectiveQuadric_iff_of_isSimilitudeWith g.property p

/-- Every element of `GO(Q)` preserves and reflects polar orthogonality. -/
@[simp]
theorem arePolarOrthogonal_goProjMap_iff {Q : QuadraticForm K V}
    (g : QuadraticMap.generalOrthogonalGroup Q) (p r : ℙ K V) :
    ArePolarOrthogonal Q (goProjMap g p) (goProjMap g r) ↔ ArePolarOrthogonal Q p r :=
  arePolarOrthogonal_mapEquiv_iff_of_isSimilitudeWith g.property p r

end SimilitudeAction

section WittTransitivity

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma linearIndependent_hyperbolicPair {Q : QuadraticForm K V} {v w : V}
    (hvQ : Q v = 0) (hwQ : Q w = 0) (hvw : QuadraticMap.polar Q v w = 1) :
    LinearIndependent K ![v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • v + c 1 • w = 0 := by simpa [Fin.sum_univ_two] using hc
  have hc0 : c 0 = 0 := by
    simpa [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_self,
      hwQ, hvw] using congrArg (fun z ↦ QuadraticMap.polar Q z w) hsum
  have hc1 : c 1 = 0 := by
    simpa [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
      hvQ, hvw] using congrArg (fun z ↦ QuadraticMap.polar Q v z) hsum
  intro i; fin_cases i <;> assumption

/-- **Witt transitivity on projective quadrics**: over a field of characteristic different from $2$,
if $Q$ is a nondegenerate quadratic form on a finite-dimensional $K$-vector space $V$, then the
orthogonal group (elements of `GO(Q)` with similitude multiplier $1$) acts transitively on
`projectiveQuadric Q`. -/
theorem exists_mem_generalOrthogonalGroup_goProjMap_eq [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) {p₁ p₂ : ℙ K V}
    (hp₁ : p₁ ∈ projectiveQuadric Q) (hp₂ : p₂ ∈ projectiveQuadric Q) :
    ∃ g : QuadraticMap.generalOrthogonalGroup Q,
      QuadraticMap.similitudeMultiplier Q g = 1 ∧ goProjMap g p₁ = p₂ := by
  induction p₁ using ind with | h v₁ hv₁ =>
  induction p₂ using ind with | h v₂ hv₂ =>
  have hQv₁ : Q v₁ = 0 := (mk_mem_projectiveQuadric_iff hv₁).mp hp₁
  have hQv₂ : Q v₂ = 0 := (mk_mem_projectiveQuadric_iff hv₂).mp hp₂
  obtain ⟨w₁, hQw₁, hvw₁⟩ :=
    QuadraticMap.exists_isotropic_polar_eq_one_of_radical_eq_bot hQ.radical_eq_bot hv₁ hQv₁
  obtain ⟨w₂, hQw₂, hvw₂⟩ :=
    QuadraticMap.exists_isotropic_polar_eq_one_of_radical_eq_bot hQ.radical_eq_bot hv₂ hQv₂
  set W₁ : Submodule K V := Submodule.span K {v₁, w₁}
  set W₂ : Submodule K V := Submodule.span K {v₂, w₂}
  have hli₁ := linearIndependent_hyperbolicPair hQv₁ hQw₁ hvw₁
  have hli₂ := linearIndependent_hyperbolicPair hQv₂ hQw₂ hvw₂
  have hspan₁ : Submodule.span K (Set.range ![v₁, w₁]) = W₁ := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  have hspan₂ : Submodule.span K (Set.range ![v₂, w₂]) = W₂ := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  let b₁ : Module.Basis (Fin 2) K W₁ :=
    (Module.Basis.span hli₁).map (LinearEquiv.ofEq _ _ hspan₁)
  let b₂ : Module.Basis (Fin 2) K W₂ :=
    (Module.Basis.span hli₂).map (LinearEquiv.ofEq _ _ hspan₂)
  let fLin : W₁ ≃ₗ[K] W₂ := b₁.equiv b₂ (Equiv.refl (Fin 2))
  have hb₁0 : (b₁ 0 : V) = v₁ := by simp [b₁]
  have hb₁1 : (b₁ 1 : V) = w₁ := by simp [b₁]
  have hb₂0 : (b₂ 0 : V) = v₂ := by simp [b₂]
  have hb₂1 : (b₂ 1 : V) = w₂ := by simp [b₂]
  have hf_map : ∀ x : W₁, Q (fLin x : V) = Q (x : V) := fun x ↦ by
    have hx : x = b₁.repr x 0 • b₁ 0 + b₁.repr x 1 • b₁ 1 := by
      have hsr := (b₁.sum_repr x).symm; rwa [Fin.sum_univ_two] at hsr
    have hfx : fLin x = b₁.repr x 0 • b₂ 0 + b₁.repr x 1 • b₂ 1 := by
      conv_lhs => rw [hx]
      simp [fLin]
    have hxV : (x : V) = b₁.repr x 0 • v₁ + b₁.repr x 1 • w₁ := by
      simpa [hb₁0, hb₁1] using congrArg Subtype.val hx
    have hfxV : (fLin x : V) = b₁.repr x 0 • v₂ + b₁.repr x 1 • w₂ := by
      simpa [hb₂0, hb₂1] using congrArg Subtype.val hfx
    rw [hxV, hfxV, QuadraticMap.map_add Q, QuadraticMap.map_add Q, QuadraticMap.map_smul,
      QuadraticMap.map_smul, QuadraticMap.map_smul, QuadraticMap.map_smul,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      hQv₁, hQw₁, hvw₁, hQv₂, hQw₂, hvw₂]
  let fIso : (Q.restrict W₁).IsometryEquiv (Q.restrict W₂) :=
    { fLin with map_app' := hf_map }
  obtain ⟨eH⟩ := Q.equivalent_restrict_span_pair_hyperbolicPlane hQv₁ hQw₁ hvw₁
  have hW₁ : (Q.restrict W₁).Nondegenerate :=
    eH.symm.nondegenerate_iff.mp TauCeti.nondegenerate_hyperbolicPlane
  obtain ⟨e, he⟩ := fIso.exists_extension hW₁
  let g : QuadraticMap.generalOrthogonalGroup Q :=
    ⟨(e.toLinearEquiv, 1), fun x ↦ by simp [e.map_app x]⟩
  refine ⟨g, rfl, ?_⟩
  rw [goProjMap_mk]
  have hev₁ : e v₁ = v₂ := by
    have h := he (b₁ 0)
    have hf0 : (fIso (b₁ 0) : V) = v₂ := by change (fLin (b₁ 0) : V) = v₂; simp [fLin, hb₂0]
    rwa [hb₁0, hf0] at h
  exact (mk_eq_mk_iff' K _ _ _ hv₂).mpr ⟨1, by rw [one_smul]; exact hev₁.symm⟩

end WittTransitivity

/-! ### 2. Canonical elliptic quadric forms and affine chart -/

section EllipticForms

section CommRing

variable {K : Type*} [CommRing K]

/-- Canonical binary quadratic form `(Z, T) ↦ T^2 - β * Z * T - α * Z^2` on `K × K`. -/
def anisoBinaryForm (α β : K) : QuadraticForm K (K × K) :=
  LinearMap.BilinMap.toQuadraticMap
    ((LinearMap.mul K K).compl₁₂ (LinearMap.snd K K K) (LinearMap.snd K K K) -
      β • (LinearMap.mul K K).compl₁₂ (LinearMap.fst K K K) (LinearMap.snd K K K) -
      α • (LinearMap.mul K K).compl₁₂ (LinearMap.fst K K K) (LinearMap.fst K K K))

/-- Evaluating `anisoBinaryForm α β` at `(Z, T)` yields `T ^ 2 - β * Z * T - α * Z ^ 2`. -/
@[simp, grind =]
theorem anisoBinaryForm_apply (α β : K) (x : K × K) :
    anisoBinaryForm α β x = x.2 ^ 2 - β * x.1 * x.2 - α * x.1 ^ 2 := by
  change x.2 * x.2 - β * (x.1 * x.2) - α * (x.1 * x.1) = _; ring

/-- Explicit formula for the polar form of `anisoBinaryForm α β`. -/
theorem polar_anisoBinaryForm (α β : K) (x y : K × K) :
    QuadraticMap.polar (anisoBinaryForm α β) x y =
      2 * x.2 * y.2 - β * (x.1 * y.2 + x.2 * y.1) - 2 * α * x.1 * y.1 := by
  simp only [QuadraticMap.polar, anisoBinaryForm_apply, Prod.fst_add, Prod.snd_add]; ring

/-- Canonical 4-variable quadratic form
`v ↦ v 2 ^ 2 - β * v 1 * v 2 - α * v 1 ^ 2 - v 0 * v 3` on `Fin 4 → K` (in coordinates
`(R, Z, T, U)`, `T^2 - β Z T - α Z^2 - R U`). -/
def ellipticFourForm (α β : K) : QuadraticForm K (Fin 4 → K) :=
  LinearMap.BilinMap.toQuadraticMap
    ((LinearMap.mul K K).compl₁₂ (LinearMap.proj (2 : Fin 4)) (LinearMap.proj 2) -
      β • (LinearMap.mul K K).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 2) -
      α • (LinearMap.mul K K).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1) -
      (LinearMap.mul K K).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 3))

/-- Evaluating `ellipticFourForm α β` at `v : Fin 4 → K`. -/
@[simp, grind =]
theorem ellipticFourForm_apply (α β : K) (v : Fin 4 → K) :
    ellipticFourForm α β v = v 2 ^ 2 - β * v 1 * v 2 - α * v 1 ^ 2 - v 0 * v 3 := by
  change v 2 * v 2 - β * (v 1 * v 2) - α * (v 1 * v 1) - v 0 * v 3 = _; ring

/-- Explicit formula for the polar form of `ellipticFourForm α β`. -/
theorem polar_ellipticFourForm (α β : K) (u v : Fin 4 → K) :
    QuadraticMap.polar (ellipticFourForm α β) u v =
      2 * u 2 * v 2 - β * (u 1 * v 2 + u 2 * v 1) - 2 * α * u 1 * v 1 -
        (u 0 * v 3 + u 3 * v 0) := by
  simp only [QuadraticMap.polar, ellipticFourForm_apply, Pi.add_apply]; ring

/-- Canonical 6-variable elliptic quadratic form
`v ↦ v 0 * v 5 - (v 3 ^ 2 - β * v 2 * v 3 - α * v 2 ^ 2 - v 1 * v 4)` on `Fin 6 → K`
(in coordinates `(a, R, Z, T, U, b)`, `a b + R U + α Z^2 + β Z T - T^2`). -/
def ellipticSixForm (α β : K) : QuadraticForm K (Fin 6 → K) :=
  LinearMap.BilinMap.toQuadraticMap
    ((LinearMap.mul K K).compl₁₂ (LinearMap.proj (0 : Fin 6)) (LinearMap.proj 5) -
      ((LinearMap.mul K K).compl₁₂ (LinearMap.proj 3) (LinearMap.proj 3) -
        β • (LinearMap.mul K K).compl₁₂ (LinearMap.proj 2) (LinearMap.proj 3) -
        α • (LinearMap.mul K K).compl₁₂ (LinearMap.proj 2) (LinearMap.proj 2) -
        (LinearMap.mul K K).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 4)))

/-- Evaluating `ellipticSixForm α β` at `v : Fin 6 → K`. -/
@[simp, grind =]
theorem ellipticSixForm_apply (α β : K) (v : Fin 6 → K) :
    ellipticSixForm α β v =
      v 0 * v 5 - (v 3 ^ 2 - β * v 2 * v 3 - α * v 2 ^ 2 - v 1 * v 4) := by
  change v 0 * v 5 - (v 3 * v 3 - β * (v 2 * v 3) - α * (v 2 * v 2) - v 1 * v 4) = _; ring

/-- Explicit formula for the polar form of `ellipticSixForm α β`. -/
theorem polar_ellipticSixForm (α β : K) (u v : Fin 6 → K) :
    QuadraticMap.polar (ellipticSixForm α β) u v =
      u 0 * v 5 + u 5 * v 0 + u 1 * v 4 + u 4 * v 1 +
        2 * α * u 2 * v 2 + β * (u 2 * v 3 + u 3 * v 2) - 2 * u 3 * v 3 := by
  simp only [QuadraticMap.polar, ellipticSixForm_apply, Pi.add_apply]; ring

/-- The determinant of the polar Gram matrix of `ellipticSixForm α β` in the standard basis
`Pi.basisFun K (Fin 6)` is `-(4 * α + β ^ 2)`. -/
theorem det_toMatrix_polarBilin_ellipticSixForm (α β : K) :
    (LinearMap.BilinForm.toMatrix (Pi.basisFun K (Fin 6))
      (ellipticSixForm α β).polarBilin).det = -(4 * α + β ^ 2) := by
  let M : Matrix (Fin 6) (Fin 6) K :=
    LinearMap.BilinForm.toMatrix (Pi.basisFun K (Fin 6)) (ellipticSixForm α β).polarBilin
  have hM : ∀ i j : Fin 6, M i j =
      QuadraticMap.polar (ellipticSixForm α β) (Pi.single i 1) (Pi.single j 1) := fun i j ↦ by
    simp [M, LinearMap.BilinForm.toMatrix_apply, Pi.basisFun_apply]
  let e : (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) ≃ Fin 6 :=
    { toFun := Sum.elim ![0, 5] (Sum.elim ![1, 4] ![2, 3])
      invFun := ![Sum.inl 0, Sum.inr (Sum.inl 0), Sum.inr (Sum.inr 0),
        Sum.inr (Sum.inr 1), Sum.inr (Sum.inl 1), Sum.inl 1]
      left_inv := fun x ↦ by rcases x with i | (i | i) <;> fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let A : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if i = j then 0 else 1
  let C : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 * α else β) else (if j = 0 then β else -2)
  have hblock : M.submatrix e e =
      Matrix.fromBlocks A 0 0 (Matrix.fromBlocks A 0 0 C) := by
    ext x y
    rcases x with i | (i | i) <;> rcases y with j | (j | j) <;>
      fin_cases i <;> fin_cases j <;> simp [e, A, C, hM, polar_ellipticSixForm]
  have hdetA : A.det = -1 := by rw [Matrix.det_fin_two]; simp [A]
  have hdetC : C.det = -(4 * α + β ^ 2) := by
    rw [Matrix.det_fin_two]; simp only [C, Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
    ring
  change M.det = -(4 * α + β ^ 2)
  rw [← Matrix.det_reindex_self e.symm M, Matrix.reindex_apply, Equiv.symm_symm, hblock,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂, hdetA, hdetC]
  ring

end CommRing

section FieldElliptic

variable {K : Type*} [Field K]

private lemma natDegree_quadPoly (α β : K) : (X ^ 2 - C β * X - C α : K[X]).natDegree = 2 := by
  have hp : (X ^ 2 - C β * X - C α : K[X]) = X ^ 2 + (-C β * X - C α) := by ring
  rw [hp, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow 2
  · rw [natDegree_X_pow 2]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ (by simp))
    rw [← C_neg]; exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)

/-- Over a field `K`, if `X^2 - C β * X - C α` is irreducible, then `anisoBinaryForm α β` is
anisotropic. -/
theorem anisotropic_anisoBinaryForm_of_irreducible {α β : K}
    (hirr : Irreducible (X ^ 2 - C β * X - C α)) : (anisoBinaryForm α β).Anisotropic := by
  intro ⟨z, t⟩ h
  rw [anisoBinaryForm_apply] at h
  by_cases hz : z = 0
  · subst hz; exact Prod.ext rfl (by simpa using h)
  · exfalso
    set p : K[X] := X ^ 2 - C β * X - C α
    have hroot : p.IsRoot (t / z) := by
      simp only [Polynomial.IsRoot.def, p, eval_sub, eval_pow, eval_mul, eval_C, eval_X]
      field_simp [hz]; linear_combination h
    have hdeg : p.natDegree = 2 := natDegree_quadPoly α β
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    rcases hirr.isUnit_or_isUnit hq with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; simp at h0
    · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hdeg1 : p.natDegree = 1 := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hu.ne_zero, hq0, add_zero,
          Polynomial.natDegree_X_sub_C]
      omega

/-- Over a field `K`, if `δ : K` is not a square then `X^2 - C 0 * X - C δ` is irreducible. -/
theorem irreducible_X_sq_sub_C_of_not_isSquare {δ : K} (hδ : ¬ IsSquare δ) :
    Irreducible (X ^ 2 - C (0 : K) * X - C δ) := by
  set p : K[X] := X ^ 2 - C (0 : K) * X - C δ
  have hdeg : p.natDegree = 2 := natDegree_quadPoly δ 0
  have hne : p ≠ 0 := fun h ↦ by simp [h] at hdeg
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hne (by simp [hab, h])
  have hb0 : b ≠ 0 := fun h ↦ hne (by simp [hab, h])
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha : a.natDegree = 0
  · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl))
  · by_cases hb : b.natDegree = 0
    · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl))
    · exfalso
      obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
        (by rw [Polynomial.degree_eq_natDegree ha0, show a.natDegree = 1 by omega]; rfl)
      have hpr : p.IsRoot r := by rw [Polynomial.IsRoot.def, hab, eval_mul, hr, zero_mul]
      simp only [Polynomial.IsRoot.def, p, eval_sub, eval_pow, eval_mul, eval_X, eval_C,
        zero_mul, sub_zero, sub_eq_zero] at hpr
      exact hδ ⟨r, by linear_combination -hpr⟩

/-- When `2` is invertible in `K`, irreducibility of `X^2 - C β * X - C α` implies
`4 * α + β ^ 2 ≠ 0`. -/
theorem four_mul_add_sq_ne_zero_of_irreducible [Invertible (2 : K)] {α β : K}
    (hirr : Irreducible (X ^ 2 - C β * X - C α)) : 4 * α + β ^ 2 ≠ 0 := fun hdisc ↦ by
  have hzero : anisoBinaryForm α β (2, β) = 0 := by
    rw [anisoBinaryForm_apply]; linear_combination -hdisc
  exact (isUnit_of_invertible (2 : K)).ne_zero
    (congrArg Prod.fst (anisotropic_anisoBinaryForm_of_irreducible hirr (2, β) hzero))

/-- The polar bilinear form of `ellipticFourForm α β` has trivial kernel whenever
`4 * α + β ^ 2 ≠ 0` (holding in characteristic `2` precisely when `β ≠ 0`). -/
theorem ker_polarBilin_ellipticFourForm_eq_bot {α β : K} (h : 4 * α + β ^ 2 ≠ 0) :
    LinearMap.ker (ellipticFourForm α β).polarBilin = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hpol : ∀ v : Fin 4 → K, QuadraticMap.polar (ellipticFourForm α β) u v = 0 := fun v ↦ by
    simpa [QuadraticMap.polarBilin_apply_apply] using
      LinearMap.congr_fun (LinearMap.mem_ker.mp hu) v
  have h0 : u 0 = 0 := by simpa [polar_ellipticFourForm, Pi.single_apply] using hpol (Pi.single 3 1)
  have h3 : u 3 = 0 := by simpa [polar_ellipticFourForm, Pi.single_apply] using hpol (Pi.single 0 1)
  have h1eq : -β * u 2 - 2 * α * u 1 = 0 := by
    have hv := hpol (Pi.single 1 1); rw [polar_ellipticFourForm] at hv; simp at hv
    linear_combination hv
  have h2eq : 2 * u 2 - β * u 1 = 0 := by
    have hv := hpol (Pi.single 2 1); rw [polar_ellipticFourForm] at hv; simp at hv
    linear_combination hv
  have h1 : u 1 = 0 := (mul_eq_zero.mp (show (4 * α + β ^ 2) * u 1 = 0 by
    linear_combination -2 * h1eq - β * h2eq)).resolve_left h
  have h2 : u 2 = 0 := (mul_eq_zero.mp (show (4 * α + β ^ 2) * u 2 = 0 by
    linear_combination -β * h1eq + 2 * α * h2eq)).resolve_left h
  ext i; fin_cases i <;> simp [h0, h1, h2, h3]

/-- `ellipticFourForm α β` is nondegenerate whenever `4 * α + β ^ 2 ≠ 0`. -/
theorem nondegenerate_ellipticFourForm {α β : K} (h : 4 * α + β ^ 2 ≠ 0) :
    (ellipticFourForm α β).Nondegenerate :=
  QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot (ker_polarBilin_ellipticFourForm_eq_bot h)

/-- The polar bilinear form of `ellipticSixForm α β` has trivial kernel whenever
`4 * α + β ^ 2 ≠ 0` (holding in characteristic `2` precisely when `β ≠ 0`). -/
theorem ker_polarBilin_ellipticSixForm_eq_bot {α β : K} (h : 4 * α + β ^ 2 ≠ 0) :
    LinearMap.ker (ellipticSixForm α β).polarBilin = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hpol : ∀ v : Fin 6 → K, QuadraticMap.polar (ellipticSixForm α β) u v = 0 := fun v ↦ by
    simpa [QuadraticMap.polarBilin_apply_apply] using
      LinearMap.congr_fun (LinearMap.mem_ker.mp hu) v
  have h0 : u 0 = 0 := by simpa [polar_ellipticSixForm, Pi.single_apply] using hpol (Pi.single 5 1)
  have h5 : u 5 = 0 := by simpa [polar_ellipticSixForm, Pi.single_apply] using hpol (Pi.single 0 1)
  have h1 : u 1 = 0 := by simpa [polar_ellipticSixForm, Pi.single_apply] using hpol (Pi.single 4 1)
  have h4 : u 4 = 0 := by simpa [polar_ellipticSixForm, Pi.single_apply] using hpol (Pi.single 1 1)
  have h2eq : 2 * α * u 2 + β * u 3 = 0 := by
    have hv := hpol (Pi.single 2 1); rw [polar_ellipticSixForm] at hv; simp at hv
    linear_combination hv
  have h3eq : β * u 2 - 2 * u 3 = 0 := by
    have hv := hpol (Pi.single 3 1); rw [polar_ellipticSixForm] at hv; simp at hv
    linear_combination hv
  have h2 : u 2 = 0 := (mul_eq_zero.mp (show (4 * α + β ^ 2) * u 2 = 0 by
    linear_combination 2 * h2eq + β * h3eq)).resolve_left h
  have h3 : u 3 = 0 := (mul_eq_zero.mp (show (4 * α + β ^ 2) * u 3 = 0 by
    linear_combination β * h2eq - 2 * α * h3eq)).resolve_left h
  ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]

/-- `ellipticSixForm α β` is nondegenerate whenever `4 * α + β ^ 2 ≠ 0`. -/
theorem nondegenerate_ellipticSixForm {α β : K} (h : 4 * α + β ^ 2 ≠ 0) :
    (ellipticSixForm α β).Nondegenerate :=
  QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot (ker_polarBilin_ellipticSixForm_eq_bot h)

/-- When `2` is invertible in `K`, the associated halved symmetric bilinear matrix of
`ellipticSixForm α 0` in the standard basis has determinant `-α / 16`. -/
theorem det_toMatrix_associated_ellipticSixForm_zero [Invertible (2 : K)] (α : K) :
    (LinearMap.BilinForm.toMatrix (Pi.basisFun K (Fin 6))
      (QuadraticMap.associated (ellipticSixForm α 0))).det = -α / 16 := by
  have hassoc : (QuadraticMap.associated (ellipticSixForm α 0) :
      LinearMap.BilinForm K (Fin 6 → K)) =
      (⅟(2 : K)) • (ellipticSixForm α 0).polarBilin := by
    ext x y
    change ⅟(2 : K) • QuadraticMap.polar (ellipticSixForm α 0) (Pi.single x 1) (Pi.single y 1) =
      ⅟(2 : K) * QuadraticMap.polar (ellipticSixForm α 0) (Pi.single x 1) (Pi.single y 1)
    rw [smul_eq_mul]
  rw [hassoc, map_smul, Matrix.det_smul, Fintype.card_fin,
    det_toMatrix_polarBilin_ellipticSixForm, invOf_eq_inv]
  have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
  have h16 : (16 : K) ≠ 0 := by
    rw [show (16 : K) = (2 : K) ^ 4 by norm_num]; exact pow_ne_zero 4 h2
  field_simp [h2, h16]; ring

/-- When `2` is invertible, `ellipticSixForm α β` is isometric to the orthogonal sum of two
hyperbolic planes and `-anisoBinaryForm α β`. -/
theorem equivalent_ellipticSixForm_hyperbolic_prod [Invertible (2 : K)] (α β : K) :
    (ellipticSixForm α β).Equivalent
      (((TauCeti.hyperbolicPlane K).prod (TauCeti.hyperbolicPlane K)).prod
        (-anisoBinaryForm α β)) := by
  have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
  let e : (Fin 6 → K) ≃ₗ[K] ((Fin 2 → K) × (Fin 2 → K)) × (K × K) :=
    { toFun := fun v ↦ ((![(v 0 + v 5) / 2, (v 0 - v 5) / 2],
        ![(v 1 + v 4) / 2, (v 1 - v 4) / 2]), (v 2, v 3))
      invFun := fun p ↦ ![p.1.1 0 + p.1.1 1, p.1.2 0 + p.1.2 1, p.2.1, p.2.2,
        p.1.2 0 - p.1.2 1, p.1.1 0 - p.1.1 1]
      map_add' := fun u v ↦ by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext rfl rfl) <;>
          (ext i; fin_cases i <;> simp <;> ring)
      map_smul' := fun c v ↦ by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext rfl rfl) <;>
          (ext i; fin_cases i <;> simp <;> ring)
      left_inv := fun v ↦ by
        ext i
        fin_cases i <;>
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          (field_simp [h2]; ring)
      right_inv := fun p ↦ by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext rfl rfl) <;>
          (ext i; fin_cases i <;>
            simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>
            (field_simp [h2]; ring)) }
  refine ⟨{ e with map_app' := fun v ↦ ?_ }⟩
  simp only [QuadraticMap.prod_apply, TauCeti.hyperbolicPlane_apply, neg_apply,
    anisoBinaryForm_apply, ellipticSixForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, e]
  field_simp [h2]; ring

/-- Over a field of characteristic different from `2` with `X^2 - C β * X - C α` irreducible, the
Witt index of `ellipticSixForm α β` in `TauCeti.RegularFormClass K` is `2`. -/
theorem wittIndex_formClass_ellipticSixForm [Invertible (2 : K)] {α β : K}
    (hirr : Irreducible (X ^ 2 - C β * X - C α)) :
    TauCeti.RegularFormClass.wittIndex
      (TauCeti.formClass (ellipticSixForm α β)
        (nondegenerate_ellipticSixForm (four_mul_add_sq_ne_zero_of_irreducible hirr))) = 2 := by
  have han : (-anisoBinaryForm α β).Anisotropic := fun x hx ↦
    anisotropic_anisoBinaryForm_of_irreducible hirr x (neg_eq_zero.mp hx)
  have hndA : (-anisoBinaryForm α β).Nondegenerate := han.nondegenerate
  have hndH : (TauCeti.hyperbolicPlane K).Nondegenerate := TauCeti.nondegenerate_hyperbolicPlane
  have hfc : TauCeti.formClass (ellipticSixForm α β)
      (nondegenerate_ellipticSixForm (four_mul_add_sq_ne_zero_of_irreducible hirr)) =
      2 • TauCeti.hyperbolicClass K + TauCeti.formClass (-anisoBinaryForm α β) hndA := by
    rw [(TauCeti.formClass_eq_iff _ _ _ ((hndH.prod hndH).prod hndA)).mpr
        (equivalent_ellipticSixForm_hyperbolic_prod α β),
      TauCeti.formClass_prod _ (hndH.prod hndH) _ hndA,
      TauCeti.formClass_prod _ hndH _ hndH,
      TauCeti.formClass_hyperbolicPlane, two_nsmul]
  obtain ⟨p, hp⟩ := TauCeti.exists_presentedForm_equivalent (-anisoBinaryForm α β) hndA
  have hanC : (TauCeti.formClass (-anisoBinaryForm α β) hndA).Anisotropic := by
    rw [TauCeti.formClass_mk _ _ p hp, TauCeti.RegularFormClass.anisotropic_mk,
      ← hp.anisotropic_iff]
    exact han
  exact TauCeti.RegularFormClass.wittIndex_eq hanC hfc

/-- Over a field of characteristic different from `2` with `X^2 - C β * X - C α` irreducible, the
anisotropic part of `ellipticSixForm α β` has rank `2` (confirming it is of elliptic / minus type
$Q^-(5, K)$). -/
theorem rank_anisotropicPart_formClass_ellipticSixForm [Invertible (2 : K)] {α β : K}
    (hirr : Irreducible (X ^ 2 - C β * X - C α)) :
    (TauCeti.RegularFormClass.anisotropicPart
      (TauCeti.formClass (ellipticSixForm α β)
        (nondegenerate_ellipticSixForm
          (four_mul_add_sq_ne_zero_of_irreducible hirr)))).rank = 2 := by
  have hrank := TauCeti.RegularFormClass.rank_eq_two_mul_wittIndex_add
    (TauCeti.formClass (ellipticSixForm α β)
      (nondegenerate_ellipticSixForm (four_mul_add_sq_ne_zero_of_irreducible hirr)))
  rw [TauCeti.rank_formClass, Module.finrank_fin_fun,
    wittIndex_formClass_ellipticSixForm hirr] at hrank
  omega

end FieldElliptic

/-! #### Affine chart on `projectiveQuadric (ellipticSixForm α β)` -/

section AffineChart

/-- The point at infinity `P_∞ = [1 : 0 : 0 : 0 : 0 : 0]` on `ℙ K (Fin 6 → K)`. -/
def pInfty (K : Type*) [Field K] : ℙ K (Fin 6 → K) :=
  mk K ![1, 0, 0, 0, 0, 0] (fun h ↦ one_ne_zero (congrFun h 0))

/-- Definitional unfolding of `Projectivization.pInfty`. -/
theorem pInfty_def (K : Type*) [Field K] :
    pInfty K = mk K ![1, 0, 0, 0, 0, 0] (fun h ↦ one_ne_zero (congrFun h 0)) := rfl

variable {K : Type*} [Field K]

/-- The point at infinity `pInfty K` lies on `projectiveQuadric (ellipticSixForm α β)` for every
`α, β : K`. -/
@[simp]
theorem pInfty_mem_projectiveQuadric (α β : K) :
    pInfty K ∈ projectiveQuadric (ellipticSixForm α β) := by
  rw [pInfty_def, mk_mem_projectiveQuadric_iff, ellipticSixForm_apply]; simp

/-- The affine chart embedding `x ↦ [(ellipticFourForm α β x, x 0, x 1, x 2, x 3, 1)]` from
`Fin 4 → K` into `ℙ K (Fin 6 → K)`. -/
def affineQuadricPoint (α β : K) (x : Fin 4 → K) : ℙ K (Fin 6 → K) :=
  mk K ![ellipticFourForm α β x, x 0, x 1, x 2, x 3, 1] (fun h ↦ one_ne_zero (congrFun h 5))

/-- Definitional unfolding of `Projectivization.affineQuadricPoint`. -/
theorem affineQuadricPoint_def (α β : K) (x : Fin 4 → K) :
    affineQuadricPoint α β x =
      mk K ![ellipticFourForm α β x, x 0, x 1, x 2, x 3, 1]
        (fun h ↦ one_ne_zero (congrFun h 5)) := rfl

/-- Every affine chart point `affineQuadricPoint α β x` lies on
`projectiveQuadric (ellipticSixForm α β)`. -/
@[simp]
theorem affineQuadricPoint_mem_projectiveQuadric (α β : K) (x : Fin 4 → K) :
    affineQuadricPoint α β x ∈ projectiveQuadric (ellipticSixForm α β) := by
  rw [affineQuadricPoint_def, mk_mem_projectiveQuadric_iff, ellipticSixForm_apply,
    ellipticFourForm_apply]
  simp

/-- No affine chart point `affineQuadricPoint α β x` is polar-orthogonal to `pInfty K`. -/
@[simp]
theorem not_arePolarOrthogonal_pInfty_affineQuadricPoint (α β : K) (x : Fin 4 → K) :
    ¬ ArePolarOrthogonal (ellipticSixForm α β) (pInfty K) (affineQuadricPoint α β x) := by
  rw [pInfty_def, affineQuadricPoint_def, arePolarOrthogonal_mk_iff, polar_ellipticSixForm]; simp

/-- The affine chart map `affineQuadricPoint α β : (Fin 4 → K) → ℙ K (Fin 6 → K)` is injective. -/
theorem affineQuadricPoint_injective (α β : K) :
    Function.Injective (affineQuadricPoint α β) := by
  intro x y hxy
  rw [affineQuadricPoint_def, affineQuadricPoint_def, mk_eq_mk_iff] at hxy
  obtain ⟨c, hc⟩ := hxy
  have hc1 : (c : K) = 1 := by simpa [Units.smul_def] using congrFun hc 5
  ext i
  fin_cases i
  · simpa [Units.smul_def, hc1] using (congrFun hc 1).symm
  · simpa [Units.smul_def, hc1] using (congrFun hc 2).symm
  · simpa [Units.smul_def, hc1] using (congrFun hc 3).symm
  · simpa [Units.smul_def, hc1] using (congrFun hc 4).symm

/-- **Affine chart bijection**: over any field `K` (including characteristic `2`), a point `p`
lies on `projectiveQuadric (ellipticSixForm α β)` and is not polar-orthogonal to `pInfty K` if and
only if `p = affineQuadricPoint α β x` for some (necessarily unique) `x : Fin 4 → K`. -/
theorem mem_projectiveQuadric_not_arePolarOrthogonal_pInfty_iff (α β : K)
    {p : ℙ K (Fin 6 → K)} :
    (p ∈ projectiveQuadric (ellipticSixForm α β) ∧
      ¬ ArePolarOrthogonal (ellipticSixForm α β) (pInfty K) p) ↔
      ∃ x : Fin 4 → K, p = affineQuadricPoint α β x := by
  refine ⟨fun ⟨hpQ, hpN⟩ ↦ ?_, ?_⟩
  · induction p using ind with | h v hv =>
    have hvQ : ellipticSixForm α β v = 0 := (mk_mem_projectiveQuadric_iff hv).mp hpQ
    have hv5 : v 5 ≠ 0 := by
      rw [pInfty_def, arePolarOrthogonal_mk_iff, polar_ellipticSixForm] at hpN; simpa using hpN
    let x : Fin 4 → K := ![v 1 / v 5, v 2 / v 5, v 3 / v 5, v 4 / v 5]
    refine ⟨x, ?_⟩
    rw [affineQuadricPoint_def, mk_eq_mk_iff]
    refine ⟨Units.mk0 (v 5) hv5, ?_⟩
    have h0 : v 5 * ellipticFourForm α β x = v 0 := by
      rw [ellipticSixForm_apply] at hvQ
      rw [ellipticFourForm_apply]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hv5]; linear_combination -hvQ
    ext i
    fin_cases i
    · simpa [Units.smul_def] using h0
    · simp [Units.smul_def, x, mul_div_cancel₀ _ hv5]
    · simp [Units.smul_def, x, mul_div_cancel₀ _ hv5]
    · simp [Units.smul_def, x, mul_div_cancel₀ _ hv5]
    · simp [Units.smul_def, x, mul_div_cancel₀ _ hv5]
    · simp [Units.smul_def]
  · rintro ⟨x, rfl⟩
    exact ⟨affineQuadricPoint_mem_projectiveQuadric α β x,
      not_arePolarOrthogonal_pInfty_affineQuadricPoint α β x⟩

/-- **Orthogonality-difference equivalence**: over any field `K` (including characteristic `2`),
two affine chart points `affineQuadricPoint α β x` and `affineQuadricPoint α β y` are
polar-orthogonal on `ellipticSixForm α β` if and only if `ellipticFourForm α β (x - y) = 0`. -/
theorem arePolarOrthogonal_affineQuadricPoint_iff (α β : K) (x y : Fin 4 → K) :
    ArePolarOrthogonal (ellipticSixForm α β)
      (affineQuadricPoint α β x) (affineQuadricPoint α β y) ↔
      ellipticFourForm α β (x - y) = 0 := by
  rw [affineQuadricPoint_def, affineQuadricPoint_def, arePolarOrthogonal_mk_iff,
    polar_ellipticSixForm, ellipticFourForm_apply, ellipticFourForm_apply, ellipticFourForm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
  constructor <;> intro h <;> linear_combination h

end AffineChart

end EllipticForms

/-! ### 3. Concrete non-vacuity witnesses -/

section QuadricWitnesses

/-- Positive and negative membership witnesses on `projectiveQuadric (ellipticSixForm (2 : ℚ) 0)`,
together with polar-orthogonal and non-orthogonal point pairs. -/
theorem exists_mem_and_notMem_projectiveQuadric_rat :
    ∃ p q r : ℙ ℚ (Fin 6 → ℚ),
      p ∈ projectiveQuadric (ellipticSixForm (2 : ℚ) 0) ∧
      q ∉ projectiveQuadric (ellipticSixForm (2 : ℚ) 0) ∧
      r ∈ projectiveQuadric (ellipticSixForm (2 : ℚ) 0) ∧
      ArePolarOrthogonal (ellipticSixForm (2 : ℚ) 0) p p ∧
      ¬ ArePolarOrthogonal (ellipticSixForm (2 : ℚ) 0) p r := by
  refine ⟨pInfty ℚ, mk ℚ ![0, 0, 0, 1, 0, 0] (fun h ↦ one_ne_zero (congrFun h 3)),
    affineQuadricPoint (2 : ℚ) 0 0, pInfty_mem_projectiveQuadric 2 0, ?_,
    affineQuadricPoint_mem_projectiveQuadric 2 0 0,
    arePolarOrthogonal_self_of_mem_projectiveQuadric (pInfty_mem_projectiveQuadric 2 0),
    not_arePolarOrthogonal_pInfty_affineQuadricPoint 2 0 0⟩
  rw [mk_mem_projectiveQuadric_iff, ellipticSixForm_apply]
  norm_num

end QuadricWitnesses

end Projectivization
