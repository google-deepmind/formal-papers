module

public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Geometry.Symplectic.Cotangent.Basic
public import TauCeti.Geometry.Symplectic.LinearReduction
public import TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic

import TauCeti.Geometry.Symplectic.Cotangent.Graph
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Metabolic Quadratic Reduction and the Kashiwara–Maslov Triple Index

Witt-type metabolic signature reduction for quadratic forms over linearly ordered fields,
simultaneous transverse Lagrangian complements in finite-dimensional symplectic vector spaces,
and the Kashiwara–Maslov triple index of triples of linear and Lagrangian subspaces.

## Main declarations

* `QuadraticForm.signature`, `QuadraticForm.signature_restrict_orthogonal_eq`,
  `QuadraticForm.signature_lift_orthogonal_eq`.
* `TauCeti.SymplecticForm.exists_isLagrangian_forall_isCompl`,
  `TauCeti.SymplecticForm.kashiwaraForm`, `TauCeti.SymplecticForm.maslovTripleIndex`,
  `TauCeti.SymplecticForm.wallForm`, `TauCeti.SymplecticForm.maslovTripleIndex_cocycle`,
  `TauCeti.SymplecticForm.two_mul_abs_maslovTripleIndex_le_finrank`.

## References

* Dan Xie, *On rank two theories with eight supercharges part II: Lefschetz pencils*,
  arXiv:2311.15986 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Module QuadraticMap

namespace QuadraticForm

section CommRing
variable {R M M' : Type*} [CommRing R] [LinearOrder R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

/-- Integer signature `sigPos Q - sigNeg Q ∈ ℤ` of `Q` (`0` when infinite-dimensional). -/
noncomputable def signature (Q : _root_.QuadraticForm R M) : ℤ := (sigPos Q : ℤ) - (sigNeg Q : ℤ)

/-- Defining formula for `QuadraticForm.signature`. -/
theorem signature_def (Q : _root_.QuadraticForm R M) :
    signature Q = (sigPos Q : ℤ) - (sigNeg Q : ℤ) := rfl

/-- Negating a quadratic form negates its signature. -/
@[simp, grind =] theorem signature_neg (Q : _root_.QuadraticForm R M) :
    signature (-Q) = -signature Q := by
  rw [signature_def, signature_def, sigPos_neg, sigNeg_neg]; ring

/-- The zero quadratic form has signature `0`. -/
@[simp, grind =] theorem signature_zero : signature (0 : _root_.QuadraticForm R M) = 0 := by
  have h := signature_neg (0 : _root_.QuadraticForm R M); rw [neg_zero] at h; omega

/-- Isometric quadratic forms have equal signatures. -/
theorem signature_eq_of_equiv {Q : _root_.QuadraticForm R M} {Q' : _root_.QuadraticForm R M'}
    (h : QuadraticMap.Equivalent Q Q') : signature Q = signature Q' := by
  rw [signature_def, signature_def, h.sigPos_eq, h.sigNeg_eq]

/-- A quadratic form vanishing on two complementary submodules has signature `0`. -/
theorem signature_eq_zero_of_isCompl (Q : _root_.QuadraticForm R M) {A B : Submodule R M}
    (hAB : IsCompl A B) (hA : Q.IsTotallyIsotropic A) (hB : Q.IsTotallyIsotropic B) :
    signature Q = 0 := by rw [signature_def, sigNeg_eq_sigPos_of_isCompl Q hAB hA hB, sub_self]

section StrictOrderedRing
variable [IsStrictOrderedRing R]

/-- Positive scalar rescaling preserves `QuadraticForm.signature`. -/
@[simp, grind =] theorem signature_smul_of_pos (Q : _root_.QuadraticForm R M) {a : R} (ha : 0 < a) :
    signature (a • Q) = signature Q := by
  rw [signature_def, signature_def, sigPos_smul_of_pos Q ha, sigNeg_smul_of_pos Q ha]

/-- Negative scalar rescaling negates `QuadraticForm.signature`. -/
@[simp, grind =] theorem signature_smul_of_neg (Q : _root_.QuadraticForm R M) {a : R} (ha : a < 0) :
    signature (a • Q) = -signature Q := by
  rw [signature_def, signature_def, sigPos_smul_of_neg Q ha, sigNeg_smul_of_neg Q ha]; ring

end StrictOrderedRing
end CommRing

section TotallyIsotropicGeneral
variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

/-- Any submodule `N` totally isotropic for `Q` lies in its polar orthogonal complement `N⊥`. -/
theorem le_orthogonal_of_isTotallyIsotropic (Q : _root_.QuadraticForm R E) {N : Submodule R E}
    (hN : Q.IsTotallyIsotropic N) : N ≤ LinearMap.BilinForm.orthogonal Q.polarBilin N :=
  fun _ hx _ hy ↦ hN.polar_eq_zero hy hx

/-- For totally isotropic `N`, the preimage of `N` in `N⊥` lies in `(Q.restrict N⊥).radical`. -/
theorem comap_le_radical_restrict_orthogonal (Q : _root_.QuadraticForm R E) {N : Submodule R E}
    (hN : Q.IsTotallyIsotropic N) :
    N.comap (LinearMap.BilinForm.orthogonal Q.polarBilin N).subtype ≤
      (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin N)).radical := fun x hx ↦ by
  have hx0 : Q x.val = 0 := hN.apply_eq_zero hx
  refine QuadraticMap.mem_radical_iff'.mpr ⟨hx0, fun y ↦ ?_⟩
  have hxy0 : polar Q x.val y.val = 0 := y.property x.val hx
  rw [QuadraticMap.restrict_apply, QuadraticMap.restrict_apply, Submodule.coe_add,
    QuadraticMap.map_add Q, hx0, hxy0, zero_add, add_zero]

end TotallyIsotropicGeneral

section RestrictCodim
variable {K E : Type*} [Field K] [LinearOrder K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]

private lemma sigPos_le_sigPos_restrict_add_codim (Q : _root_.QuadraticForm K E)
    (W : Submodule K E) : sigPos Q ≤ sigPos (Q.restrict W) + (finrank K E - finrank K W) := by
  obtain ⟨U, hUrank, hUpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
  have hle_pos := le_sigPos_of_posDef (Q.restrict W) (V := U.comap W.subtype) fun ⟨⟨x, _⟩, hxU⟩ h0 ↦
    hUpos ⟨x, hxU⟩ fun h ↦ h0 (Subtype.ext (Subtype.ext (congrArg (Subtype.val : U → E) h)))
  have hU'_dim : finrank K ↥(U.comap W.subtype) = finrank K ↥(U ⊓ W) := by
    rw [← Submodule.finrank_map_subtype_eq W, Submodule.map_comap_eq, Submodule.range_subtype,
      inf_comm]
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hsup_le := Submodule.finrank_le (U ⊔ W); have hW_le := Submodule.finrank_le W; omega

end RestrictCodim

section MetabolicField
variable {K E E' : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup E'] [Module K E'] [FiniteDimensional K E']

/-- Signature is additive under orthogonal products of finite-dimensional quadratic spaces. -/
@[simp, grind =] theorem signature_prod (Q : _root_.QuadraticForm K E)
    (Q' : _root_.QuadraticForm K E') : signature (Q.prod Q') = signature Q + signature Q' := by
  rw [signature_def, signature_def, signature_def, sigPos_prod, sigNeg_prod]; push_cast; ring

/-- Quotienting by a subspace of the radical preserves `QuadraticForm.signature`. -/
theorem signature_lift (Q : _root_.QuadraticForm K E) (N : Submodule K E) (hN : N ≤ Q.radical) :
    signature (Q.lift N hN) = signature Q := by
  rw [signature_def, signature_def, sigPos_lift Q N hN, sigNeg_lift Q N hN]

/-- Factoring `Q` through a surjection `f : E →ₗ[K] F` preserves `QuadraticForm.signature`. -/
theorem signature_eq_of_comp_surjective {F : Type*} [AddCommGroup F] [Module K F]
    {Q : _root_.QuadraticForm K E} {Q' : _root_.QuadraticForm K F}
    (f : E →ₗ[K] F) (hf : Function.Surjective f) (hQ : ∀ x, Q' (f x) = Q x) :
    signature Q = signature Q' := by
  have hker : LinearMap.ker f ≤ Q.radical := QuadraticMap.le_radical_iff.mpr
    ⟨Q'.comp (f.quotKerEquivOfSurjective hf).toLinearMap, QuadraticMap.ext hQ⟩
  rw [← signature_lift Q (LinearMap.ker f) hker]
  exact signature_eq_of_equiv ⟨{
    toLinearEquiv := f.quotKerEquivOfSurjective hf
    map_app' := fun x ↦ by
      induction x using Submodule.Quotient.induction_on with | H m => exact hQ m }⟩

/-- The absolute value of `signature Q` is bounded by `finrank K E`. -/
theorem abs_signature_le_finrank (Q : _root_.QuadraticForm K E) : |signature Q| ≤ finrank K E := by
  have hsum := sigPos_add_sigNeg_add_radical (Q := Q); rw [signature_def, abs_le]; omega

/-- For totally isotropic `N`, the radical of `Q.restrict N⊥` maps onto `N ⊔ Q.radical`. -/
theorem radical_restrict_orthogonal_eq (Q : _root_.QuadraticForm K E) {N : Submodule K E}
    (hN : Q.IsTotallyIsotropic N) :
    (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin N)).radical.map
      (LinearMap.BilinForm.orthogonal Q.polarBilin N).subtype = N ⊔ Q.radical := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  set B : LinearMap.BilinForm K E := Q.polarBilin; have hBr := Q.isSymm_polarBilin.isRefl
  have hker : B.ker ≤ B.orthogonal N := fun x hx y _ ↦ hBr x y (LinearMap.congr_fun hx y)
  have hle : N ⊔ B.ker ≤ B.orthogonal N ⊓ B.orthogonal (B.orthogonal N) :=
    le_inf (sup_le (le_orthogonal_of_isTotallyIsotropic Q hN) hker)
      (sup_le (B.le_orthogonal_orthogonal hBr) fun x hx y _ ↦ hBr x y (LinearMap.congr_fun hx y))
  rw [show (Q.restrict (B.orthogonal N)).radical.map (B.orthogonal N).subtype =
      B.orthogonal N ⊓ B.orthogonal (B.orthogonal N) by
    ext x; simp only [B, Submodule.mem_map, Submodule.mem_inf, radical_eq_ker_polarBilin,
      LinearMap.mem_ker, polarBilin_restrict, LinearMap.ext_iff, LinearMap.domRestrict₁₂_apply,
      LinearMap.zero_apply, polarBilin_apply_apply]
    exact ⟨fun ⟨⟨y, hy⟩, hk, hx⟩ ↦ hx ▸ ⟨hy, fun z hz ↦ hBr y z (hk ⟨z, hz⟩)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨x, h1⟩, fun ⟨z, hz⟩ ↦ hBr z x (h2 z hz), rfl⟩⟩, radical_eq_ker_polarBilin]
  refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  have hd1 := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) N
  have hd2 := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) (B.orthogonal N)
  rw [inf_eq_right.mpr hker] at hd2; have hs := Submodule.finrank_sup_add_finrank_inf_eq N B.ker
  have hf := Submodule.finrank_mono
    (inf_le_right : B.orthogonal N ⊓ B.orthogonal (B.orthogonal N) ≤ B.orthogonal (B.orthogonal N))
  omega

/-- Metabolic positive inertia shift `sigPos Q = sigPos (Q.restrict N⊥) + codim(N⊥)`. -/
theorem sigPos_eq_sigPos_restrict_orthogonal_add (Q : _root_.QuadraticForm K E)
    {N : Submodule K E} (hN : Q.IsTotallyIsotropic N) :
    sigPos Q = sigPos (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin N)) +
      (finrank K E - finrank K (LinearMap.BilinForm.orthogonal Q.polarBilin N)) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  have h1 := sigPos_le_sigPos_restrict_add_codim Q (LinearMap.BilinForm.orthogonal Q.polarBilin N)
  have h2 : sigNeg Q ≤ sigNeg (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin N)) +
      (finrank K E - finrank K (LinearMap.BilinForm.orthogonal Q.polarBilin N)) := by
    have hneg : (-Q).restrict (LinearMap.BilinForm.orthogonal Q.polarBilin N) =
        -(Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin N)) := by ext; simp
    simpa only [sigPos_neg, hneg] using sigPos_le_sigPos_restrict_add_codim (-Q)
      (LinearMap.BilinForm.orthogonal Q.polarBilin N)
  have hsumQ := sigPos_add_sigNeg_add_radical (Q := Q)
  have hsumW := sigPos_add_sigNeg_add_radical
    (Q := Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin N))
  rw [← Submodule.finrank_map_subtype_eq (LinearMap.BilinForm.orthogonal Q.polarBilin N),
    radical_restrict_orthogonal_eq Q hN] at hsumW
  have hdim1 := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := Q.polarBilin) N
  rw [← QuadraticMap.radical_eq_ker_polarBilin] at hdim1
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq N Q.radical
  have hW := Submodule.finrank_le (LinearMap.BilinForm.orthogonal Q.polarBilin N); omega

/-- Metabolic negative inertia shift `sigNeg Q = sigNeg (Q.restrict N⊥) + codim(N⊥)`. -/
theorem sigNeg_eq_sigNeg_restrict_orthogonal_add (Q : _root_.QuadraticForm K E)
    {N : Submodule K E} (hN : Q.IsTotallyIsotropic N) :
    sigNeg Q = sigNeg (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin N)) +
      (finrank K E - finrank K (LinearMap.BilinForm.orthogonal Q.polarBilin N)) := by
  have horth : LinearMap.BilinForm.orthogonal (-Q).polarBilin N =
      LinearMap.BilinForm.orthogonal Q.polarBilin N := by
    ext x; simp [LinearMap.BilinForm.mem_orthogonal_iff, polar_neg]
  have hneg : (-Q).restrict (LinearMap.BilinForm.orthogonal Q.polarBilin N) =
      -(Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin N)) := by ext; simp
  have h := sigPos_eq_sigPos_restrict_orthogonal_add (-Q) (N := N)
    (isTotallyIsotropic_iff.mpr fun _ hx ↦ by simp [hN.apply_eq_zero hx])
  rwa [sigPos_neg, horth, hneg, sigPos_neg] at h

/-- Positive inertia index of the subquotient form `Q̅` on `N⊥ ⧸ (N ∩ N⊥)`. -/
theorem sigPos_lift_orthogonal_eq_add (Q : _root_.QuadraticForm K E) {N : Submodule K E}
    (hN : Q.IsTotallyIsotropic N) : sigPos Q =
      sigPos ((Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin N)).lift _
        (comap_le_radical_restrict_orthogonal Q hN)) +
      (finrank K E - finrank K (LinearMap.BilinForm.orthogonal Q.polarBilin N)) := by
  rw [sigPos_lift, sigPos_eq_sigPos_restrict_orthogonal_add Q hN]

/-- Negative inertia index of the subquotient form `Q̅` on `N⊥ ⧸ (N ∩ N⊥)`. -/
theorem sigNeg_lift_orthogonal_eq_add (Q : _root_.QuadraticForm K E) {N : Submodule K E}
    (hN : Q.IsTotallyIsotropic N) : sigNeg Q =
      sigNeg ((Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin N)).lift _
        (comap_le_radical_restrict_orthogonal Q hN)) +
      (finrank K E - finrank K (LinearMap.BilinForm.orthogonal Q.polarBilin N)) := by
  rw [sigNeg_lift, sigNeg_eq_sigNeg_restrict_orthogonal_add Q hN]

/-- Restricting `Q` to `N⊥` along a totally isotropic subspace `N` preserves `signature`. -/
theorem signature_restrict_orthogonal_eq (Q : _root_.QuadraticForm K E) {N : Submodule K E}
    (hN : Q.IsTotallyIsotropic N) :
    signature (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin N)) = signature Q := by
  rw [signature_def, signature_def, sigPos_eq_sigPos_restrict_orthogonal_add Q hN,
    sigNeg_eq_sigNeg_restrict_orthogonal_add Q hN]; push_cast; ring

/-- Descending `Q|_{N⊥}` to `N⊥ ⧸ N` along totally isotropic `N` preserves `signature`. -/
theorem signature_lift_orthogonal_eq (Q : _root_.QuadraticForm K E) {N : Submodule K E}
    (hN : Q.IsTotallyIsotropic N) :
    signature ((Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin N)).lift _
      (comap_le_radical_restrict_orthogonal Q hN)) = signature Q := by
  rw [signature_lift, signature_restrict_orthogonal_eq Q hN]

end MetabolicField
end QuadraticForm

namespace TauCeti.SymplecticForm

private lemma exists_notMem_finset_of_ne_top {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Nontrivial V] (ℱ : Finset (Submodule ℝ V)) (hℱ : ∀ L ∈ ℱ, L ≠ ⊤) :
    ∃ e : V, e ≠ 0 ∧ ∀ L ∈ ℱ, e ∉ L := by
  classical
  have haux : ∀ (𝒢 : Finset (Submodule ℝ V)), (∀ L ∈ 𝒢, L ≠ ⊤) → ∃ e : V, ∀ L ∈ 𝒢, e ∉ L := by
    intro 𝒢; induction 𝒢 using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨0, by simp⟩
    | @insert L₀ 𝒢' _ ih =>
      intro hne
      obtain ⟨u, hu⟩ := ih fun L hL ↦ hne L (Finset.mem_insert_of_mem hL)
      obtain ⟨v, hv⟩ := SetLike.exists_notMem_of_ne_top L₀ (hne L₀ (Finset.mem_insert_self L₀ 𝒢'))
      by_cases hu0 : u ∈ L₀
      · let S : Set (Submodule ℝ V) := ↑(insert L₀ 𝒢')
        obtain ⟨t, ht⟩ := (Set.Finite.biUnion (Finset.finite_toSet (insert L₀ 𝒢')) fun L hL ↦
          Set.Subsingleton.finite (s := {t : ℝ | u + t • v ∈ L}) fun t₁ ht₁ t₂ ht₂ ↦ by
            by_contra hne_t
            have hdiff := L.sub_mem ht₁ ht₂
            rw [show u + t₁ • v - (u + t₂ • v) = (t₁ - t₂) • v by module] at hdiff
            have hvL := (Submodule.smul_mem_iff L (sub_ne_zero.mpr hne_t)).mp hdiff
            have huL : u ∈ L := by simpa using L.sub_mem ht₁ (L.smul_mem t₁ hvL)
            exact (Finset.mem_insert.mp hL).elim (fun h ↦ hv (h ▸ hvL)) fun h ↦ hu L h huL :
          Set.Finite (⋃ L ∈ S, {t : ℝ | u + t • v ∈ L})).exists_notMem
        exact ⟨u + t • v, fun L hL hmem ↦ ht (Set.mem_biUnion hL hmem)⟩
      · exact ⟨u, fun L hL ↦ (Finset.mem_insert.mp hL).elim (fun h ↦ h ▸ hu0) (hu L)⟩
  by_cases hemp : ℱ = ∅
  · subst hemp; obtain ⟨e, he⟩ := exists_ne (0 : V); exact ⟨e, he, by simp⟩
  · obtain ⟨L₁, hL₁⟩ := Finset.ne_empty_iff_nonempty.mp hemp
    obtain ⟨e, he⟩ := haux ℱ hℱ; exact ⟨e, fun h0 ↦ he L₁ hL₁ (h0 ▸ L₁.zero_mem), he⟩

private theorem exists_isLagrangian_forall_isCompl_aux :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (ω : SymplecticForm V) (ℱ : Finset (Submodule ℝ V)),
      finrank ℝ V ≤ n → (∀ L ∈ ℱ, ω.IsLagrangian L) →
      ∃ M : Submodule ℝ V, ω.IsLagrangian M ∧ ∀ L ∈ ℱ, IsCompl L M := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro V _ _ _ ω ℱ hn hℱ
  rcases subsingleton_or_nontrivial V with _ | _
  · refine ⟨⊥, isLagrangian_bot_iff.mpr inferInstance, fun L _ ↦ ?_⟩
    rw [Subsingleton.elim L ⊥]
    exact ⟨disjoint_bot_left, codisjoint_iff.mpr (Subsingleton.elim _ _)⟩
  · classical
    obtain ⟨e, he0, he⟩ := exists_notMem_finset_of_ne_top ℱ fun L hL htop ↦
      not_subsingleton V (isLagrangian_top_iff.mp (htop ▸ hℱ L hL))
    set I : Submodule ℝ V := ℝ ∙ e; set U : Submodule ℝ V := ω.orthogonal I
    have hU_coiso : ω.IsCoisotropic U := by
      rw [isCoisotropic_iff_le, orthogonal_orthogonal]; exact isIsotropic_iff_le.mp
        (isIsotropic_span_iff.mpr fun v hv w hw ↦ by
          rw [Set.mem_singleton_iff.mp hv, Set.mem_singleton_iff.mp hw]; exact ω.self_eq_zero e)
    set q := (LinearMap.ker (ω.toBilinForm.restrict U)).mkQ
    have hU_orth_eq : ω.orthogonal U = I := ω.orthogonal_orthogonal I
    have hI_dim : finrank ℝ I = 1 := finrank_span_singleton he0
    have hU_dim : finrank ℝ I + finrank ℝ U = finrank ℝ V := ω.finrank_add_finrank_orthogonal I
    have hred_eq := hU_coiso.finrank_reducedSpace_add_finrank
    obtain ⟨Mbar, hMbar_lag, hMbar_compl⟩ := ih (finrank ℝ (ω.ReducedSpace U)) (by omega)
      (ω.reduction U) (ℱ.image fun L ↦ (L.comap U.subtype).map q) le_rfl fun L' hL' ↦ by
        obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hL'; exact (hℱ L hL).reduction_map hU_coiso
    set M : Submodule ℝ V := (Mbar.comap q).map U.subtype
    have hM_iso : ω.IsIsotropic M := isIsotropic_iff.mpr <| by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      have hred_zero := (isIsotropic_iff.mp hMbar_lag.isIsotropic) (q u) hu (q v) hv
      rwa [Submodule.mkQ_apply, Submodule.mkQ_apply, reduction_mk] at hred_zero
    have hM_dim : 2 * finrank ℝ M = finrank ℝ V := by
      have hmap_eq : finrank ℝ M = finrank ℝ ↥(Mbar.comap q) :=
        Submodule.finrank_map_subtype_eq U (Mbar.comap q)
      have hker_le : LinearMap.ker q ≤ Mbar.comap q := fun u hu ↦ by
        rw [Submodule.mem_comap, LinearMap.mem_ker.mp hu]; exact Mbar.zero_mem
      have hrk := LinearMap.finrank_range_add_finrank_ker (q.domRestrict (Mbar.comap q))
      rw [LinearMap.range_domRestrict,
        Submodule.map_comap_eq_self (fun x _ ↦ Submodule.mkQ_surjective _ x),
        ← Submodule.finrank_map_subtype_eq (Mbar.comap q) (LinearMap.ker _),
        show (LinearMap.ker (q.domRestrict (Mbar.comap q))).map (Mbar.comap q).subtype =
          LinearMap.ker q by
            ext u; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
              Submodule.subtype_apply]
            exact ⟨fun ⟨_, hx, hxu⟩ ↦ hxu ▸ hx, fun hu ↦ ⟨⟨u, hker_le hu⟩, hu, rfl⟩⟩,
        Submodule.ker_mkQ, ← Submodule.finrank_map_subtype_eq U, map_subtype_ker_restrict,
        inf_eq_right.mpr (isCoisotropic_iff_le.mp hU_coiso), hU_orth_eq, hI_dim,
        ← hmap_eq] at hrk
      have hMbar_dim : 2 * finrank ℝ Mbar = finrank ℝ (ω.ReducedSpace U) :=
        hMbar_lag.two_mul_finrank
      change finrank ℝ Mbar + 1 = finrank ℝ M at hrk; omega
    refine ⟨M, hM_iso.isLagrangian_of_finrank hM_dim, fun L hL ↦ ?_⟩
    have hdisj : Disjoint L M := Submodule.disjoint_def.mpr <| by
      rintro _ hxL ⟨u, huM, rfl⟩; change (u : V) = 0; change (u : V) ∈ L at hxL
      have hqu0 : q u = 0 := Submodule.disjoint_def.mp
        (hMbar_compl _ (Finset.mem_image_of_mem _ hL)).disjoint (q u) ⟨u, hxL, rfl⟩ huM
      have hu_ker : u ∈ LinearMap.ker (ω.toBilinForm.restrict U) := by
        rwa [← Submodule.ker_mkQ (LinearMap.ker (ω.toBilinForm.restrict U)), LinearMap.mem_ker]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (hU_orth_eq ▸ (mem_ker_restrict_iff ω U).mp hu_ker)
      by_cases hc0 : c = 0
      · rw [← hc, hc0, zero_smul]
      · rw [← hc] at hxL; exact (he L hL ((Submodule.smul_mem_iff L hc0).mp hxL)).elim
    refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
    have hL_dim := (hℱ L hL).two_mul_finrank
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq L M
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup; omega

section Transversality
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **Simultaneous Lagrangian Transversality**: any finite family `ℱ` of Lagrangian subspaces
admits a single common complementary Lagrangian subspace `M`. -/
theorem exists_isLagrangian_forall_isCompl (ω : SymplecticForm V) {ℱ : Finset (Submodule ℝ V)}
    (hℱ : ∀ L ∈ ℱ, ω.IsLagrangian L) :
    ∃ M : Submodule ℝ V, ω.IsLagrangian M ∧ ∀ L ∈ ℱ, IsCompl L M :=
  exists_isLagrangian_forall_isCompl_aux (finrank ℝ V) ω ℱ le_rfl hℱ

/-- Any four Lagrangian subspaces of `(V, ω)` admit a common transverse Lagrangian complement. -/
theorem exists_isLagrangian_isCompl₄ (ω : SymplecticForm V) {L₁ L₂ L₃ L₄ : Submodule ℝ V}
    (h₁ : ω.IsLagrangian L₁) (h₂ : ω.IsLagrangian L₂) (h₃ : ω.IsLagrangian L₃)
    (h₄ : ω.IsLagrangian L₄) : ∃ M : Submodule ℝ V,
      ω.IsLagrangian M ∧ IsCompl L₁ M ∧ IsCompl L₂ M ∧ IsCompl L₃ M ∧ IsCompl L₄ M := by
  classical
  obtain ⟨M, hM, hc⟩ := ω.exists_isLagrangian_forall_isCompl (ℱ := {L₁, L₂, L₃, L₄}) (by
    rintro L hL; simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl | rfl <;> assumption)
  exact ⟨M, hM, hc L₁ (by simp), hc L₂ (by simp), hc L₃ (by simp), hc L₄ (by simp)⟩

end Transversality

section KashiwaraDefs
variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

/-- The **Kashiwara quadratic form** `Q_{ω; L₁, L₂, L₃}` on `L₁ × L₂ × L₃`, sending
`(x₁, x₂, x₃)` to `ω(x₁, x₂) + ω(x₂, x₃) + ω(x₃, x₁)`. -/
def kashiwaraForm (ω : SymplecticForm V) (L₁ L₂ L₃ : Submodule ℝ V) :
    _root_.QuadraticForm ℝ (L₁ × L₂ × L₃) :=
  let p₁ := L₁.subtype.comp (LinearMap.fst ℝ L₁ (L₂ × L₃))
  let p₂ := L₂.subtype.comp ((LinearMap.fst ℝ L₂ L₃).comp (LinearMap.snd ℝ L₁ (L₂ × L₃)))
  let p₃ := L₃.subtype.comp ((LinearMap.snd ℝ L₂ L₃).comp (LinearMap.snd ℝ L₁ (L₂ × L₃)))
  LinearMap.BilinMap.toQuadraticMap
    (ω.toBilinForm.comp p₁ p₂ + ω.toBilinForm.comp p₂ p₃ + ω.toBilinForm.comp p₃ p₁)

/-- Defining formula for `TauCeti.SymplecticForm.kashiwaraForm`. -/
theorem kashiwaraForm_def (ω : SymplecticForm V) (L₁ L₂ L₃ : Submodule ℝ V) :
    ω.kashiwaraForm L₁ L₂ L₃ =
      let p₁ := L₁.subtype.comp (LinearMap.fst ℝ L₁ (L₂ × L₃))
      let p₂ := L₂.subtype.comp ((LinearMap.fst ℝ L₂ L₃).comp (LinearMap.snd ℝ L₁ (L₂ × L₃)))
      let p₃ := L₃.subtype.comp ((LinearMap.snd ℝ L₂ L₃).comp (LinearMap.snd ℝ L₁ (L₂ × L₃)))
      LinearMap.BilinMap.toQuadraticMap
        (ω.toBilinForm.comp p₁ p₂ + ω.toBilinForm.comp p₂ p₃ + ω.toBilinForm.comp p₃ p₁) := rfl

/-- Evaluation of `kashiwaraForm` on `(x₁, x₂, x₃) ∈ L₁ × L₂ × L₃`. -/
@[simp, grind =] theorem kashiwaraForm_apply (ω : SymplecticForm V) (L₁ L₂ L₃ : Submodule ℝ V)
    (x : L₁ × L₂ × L₃) :
    ω.kashiwaraForm L₁ L₂ L₃ x = ω x.1 x.2.1 + ω x.2.1 x.2.2 + ω x.2.2 x.1 := rfl

/-- Polarization identity `2 B_Q(x, y) = ω(x₁ - x₃, y₂) + ω(x₂ - x₁, y₃) + ω(x₃ - x₂, y₁)`. -/
theorem polar_kashiwaraForm (ω : SymplecticForm V) (L₁ L₂ L₃ : Submodule ℝ V)
    (x y : L₁ × L₂ × L₃) :
    QuadraticMap.polar (ω.kashiwaraForm L₁ L₂ L₃) x y =
      ω (x.1 - x.2.2) y.2.1 + ω (x.2.1 - x.1) y.2.2 + ω (x.2.2 - x.2.1) y.1 := by
  simp only [QuadraticMap.polar, kashiwaraForm_apply, Prod.fst_add, Prod.snd_add,
    Submodule.coe_add, map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply]
  linarith [ω.neg_eq x.2.1 y.1, ω.neg_eq x.2.2 y.2.1, ω.neg_eq x.1 y.2.2]

/-- The **Kashiwara–Maslov triple index** `τ_ω(L₁, L₂, L₃) ∈ ℤ` of three subspaces of `(V, ω)`. -/
noncomputable def maslovTripleIndex (ω : SymplecticForm V) (L₁ L₂ L₃ : Submodule ℝ V) : ℤ :=
  QuadraticForm.signature (ω.kashiwaraForm L₁ L₂ L₃)

/-- Defining formula for `TauCeti.SymplecticForm.maslovTripleIndex`. -/
theorem maslovTripleIndex_def (ω : SymplecticForm V) (L₁ L₂ L₃ : Submodule ℝ V) :
    ω.maslovTripleIndex L₁ L₂ L₃ = QuadraticForm.signature (ω.kashiwaraForm L₁ L₂ L₃) := rfl

/-- Cyclic permutation `(L₁, L₂, L₃) ↦ (L₂, L₃, L₁)` preserves `maslovTripleIndex`. -/
theorem maslovTripleIndex_rotate (ω : SymplecticForm V) (L₁ L₂ L₃ : Submodule ℝ V) :
    ω.maslovTripleIndex L₂ L₃ L₁ = ω.maslovTripleIndex L₁ L₂ L₃ :=
  QuadraticForm.signature_eq_of_equiv ⟨{
    toFun := fun x ↦ (x.2.2, x.1, x.2.1), invFun := fun y ↦ (y.2.1, y.2.2, y.1)
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_app' := fun _ ↦ by simp only [kashiwaraForm_apply]; ring }⟩

/-- Inverse cyclic permutation `(L₁, L₂, L₃) ↦ (L₃, L₁, L₂)` preserves `maslovTripleIndex`. -/
theorem maslovTripleIndex_rotate_twice (ω : SymplecticForm V) (L₁ L₂ L₃ : Submodule ℝ V) :
    ω.maslovTripleIndex L₃ L₁ L₂ = ω.maslovTripleIndex L₁ L₂ L₃ := by
  rw [maslovTripleIndex_rotate, maslovTripleIndex_rotate]

/-- Swapping the first two subspaces negates `maslovTripleIndex`. -/
theorem maslovTripleIndex_swap₁₂ (ω : SymplecticForm V) (L₁ L₂ L₃ : Submodule ℝ V) :
    ω.maslovTripleIndex L₂ L₁ L₃ = -ω.maslovTripleIndex L₁ L₂ L₃ := by
  rw [maslovTripleIndex_def, maslovTripleIndex_def, ← QuadraticForm.signature_neg]
  exact QuadraticForm.signature_eq_of_equiv ⟨{
    toFun := fun x ↦ (x.2.1, x.1, x.2.2), invFun := fun y ↦ (y.2.1, y.1, y.2.2)
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_app' := fun x ↦ by
      change -(ω x.2.1 x.1 + ω x.1 x.2.2 + ω x.2.2 x.2.1) =
        ω x.1 x.2.1 + ω x.2.1 x.2.2 + ω x.2.2 x.1
      linarith [ω.neg_eq x.1 x.2.1, ω.neg_eq x.2.1 x.2.2, ω.neg_eq x.2.2 x.1] }⟩

/-- Swapping the last two subspaces negates `maslovTripleIndex`. -/
theorem maslovTripleIndex_swap₂₃ (ω : SymplecticForm V) (L₁ L₂ L₃ : Submodule ℝ V) :
    ω.maslovTripleIndex L₁ L₃ L₂ = -ω.maslovTripleIndex L₁ L₂ L₃ := by
  rw [← maslovTripleIndex_rotate ω L₁ L₃ L₂, maslovTripleIndex_swap₁₂, maslovTripleIndex_rotate]

/-- Swapping the first and third subspaces negates `maslovTripleIndex`. -/
theorem maslovTripleIndex_swap₁₃ (ω : SymplecticForm V) (L₁ L₂ L₃ : Submodule ℝ V) :
    ω.maslovTripleIndex L₃ L₂ L₁ = -ω.maslovTripleIndex L₁ L₂ L₃ := by
  rw [← maslovTripleIndex_rotate_twice ω L₃ L₂ L₁, maslovTripleIndex_swap₁₂,
    maslovTripleIndex_rotate_twice]

/-- `maslovTripleIndex` vanishes when the first two subspaces coincide. -/
@[simp, grind =] theorem maslovTripleIndex_self₁₂ (ω : SymplecticForm V) (L L₃ : Submodule ℝ V) :
    ω.maslovTripleIndex L L L₃ = 0 := by have h := ω.maslovTripleIndex_swap₁₂ L L L₃; omega

/-- `maslovTripleIndex` vanishes when the last two subspaces coincide. -/
@[simp, grind =] theorem maslovTripleIndex_self₂₃ (ω : SymplecticForm V) (L₁ L : Submodule ℝ V) :
    ω.maslovTripleIndex L₁ L L = 0 := by have h := ω.maslovTripleIndex_swap₂₃ L₁ L L; omega

/-- `maslovTripleIndex` vanishes when the first and third subspaces coincide. -/
@[simp, grind =] theorem maslovTripleIndex_self₁₃ (ω : SymplecticForm V) (L L₂ : Submodule ℝ V) :
    ω.maslovTripleIndex L L₂ L = 0 := by have h := ω.maslovTripleIndex_swap₁₃ L L₂ L; omega

/-- **Symplectomorphism invariance**: any linear symplectomorphism preserves `maslovTripleIndex`. -/
theorem IsSymplectomorphism.maslovTripleIndex_map {ω : SymplecticForm V}
    {ω' : SymplecticForm V'} {e : V ≃ₗ[ℝ] V'} (he : IsSymplectomorphism ω ω' e)
    (L₁ L₂ L₃ : Submodule ℝ V) :
    ω'.maslovTripleIndex (L₁.map e.toLinearMap) (L₂.map e.toLinearMap) (L₃.map e.toLinearMap) =
      ω.maslovTripleIndex L₁ L₂ L₃ :=
  (QuadraticForm.signature_eq_of_equiv ⟨{
    toLinearEquiv := (e.submoduleMap L₁).prodCongr
      ((e.submoduleMap L₂).prodCongr (e.submoduleMap L₃))
    map_app' := fun x ↦ by
      change ω' (e x.1) (e x.2.1) + ω' (e x.2.1) (e x.2.2) + ω' (e x.2.2) (e x.1) =
        ω x.1 x.2.1 + ω x.2.1 x.2.2 + ω x.2.2 x.1
      rw [he.apply, he.apply, he.apply] }⟩).symm

/-- Conformal rescaling of the Kashiwara quadratic form: `Q_{c • ω} = c • Q_ω`. -/
@[simp, grind =] theorem kashiwaraForm_rescale (ω : SymplecticForm V) {c : ℝ} (hc : c ≠ 0)
    (L₁ L₂ L₃ : Submodule ℝ V) :
    (ω.rescale c hc).kashiwaraForm L₁ L₂ L₃ = c • ω.kashiwaraForm L₁ L₂ L₃ := by
  ext x; simp only [kashiwaraForm_apply, rescale_apply, smul_apply, smul_eq_mul]; ring

/-- Positive rescaling `c • ω` (`0 < c`) preserves `maslovTripleIndex`. -/
@[simp, grind =] theorem maslovTripleIndex_rescale_of_pos (ω : SymplecticForm V) {c : ℝ}
    (hc : 0 < c) (L₁ L₂ L₃ : Submodule ℝ V) :
    (ω.rescale c hc.ne').maslovTripleIndex L₁ L₂ L₃ = ω.maslovTripleIndex L₁ L₂ L₃ := by
  rw [maslovTripleIndex_def, maslovTripleIndex_def, kashiwaraForm_rescale ω hc.ne',
    QuadraticForm.signature_smul_of_pos _ hc]

/-- Negative rescaling `c • ω` (`c < 0`) negates `maslovTripleIndex`. -/
@[simp, grind =] theorem maslovTripleIndex_rescale_of_neg (ω : SymplecticForm V) {c : ℝ}
    (hc : c < 0) (L₁ L₂ L₃ : Submodule ℝ V) :
    (ω.rescale c hc.ne).maslovTripleIndex L₁ L₂ L₃ = -ω.maslovTripleIndex L₁ L₂ L₃ := by
  rw [maslovTripleIndex_def, maslovTripleIndex_def, kashiwaraForm_rescale ω hc.ne,
    QuadraticForm.signature_smul_of_neg _ hc]

/-- Negating the symplectic form (`(-1) • ω`) negates `maslovTripleIndex`. -/
@[grind =] theorem maslovTripleIndex_neg (ω : SymplecticForm V) (h : (-1 : ℝ) ≠ 0)
    (L₁ L₂ L₃ : Submodule ℝ V) :
    (ω.rescale (-1) h).maslovTripleIndex L₁ L₂ L₃ = -ω.maslovTripleIndex L₁ L₂ L₃ :=
  ω.maslovTripleIndex_rescale_of_neg (by norm_num) L₁ L₂ L₃

/-- Full conformal rescaling law for `maslovTripleIndex` under any nonzero scalar `c ≠ 0`. -/
theorem maslovTripleIndex_rescale (ω : SymplecticForm V) {c : ℝ} (hc : c ≠ 0)
    (L₁ L₂ L₃ : Submodule ℝ V) :
    (ω.rescale c hc).maslovTripleIndex L₁ L₂ L₃ =
      if 0 < c then ω.maslovTripleIndex L₁ L₂ L₃ else -ω.maslovTripleIndex L₁ L₂ L₃ := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · rw [ite_eq_right (not_lt.mpr hneg.le), ω.maslovTripleIndex_rescale_of_neg hneg]
  · rw [ite_eq_left hpos, ω.maslovTripleIndex_rescale_of_pos hpos]

/-- The **Wall quadratic form** `x₂ ↦ ω(π₁(x₂), π₃(x₂))` on `L₂` for `h : IsCompl L₁ L₃`. -/
noncomputable def wallForm (ω : SymplecticForm V) {L₁ L₃ : Submodule ℝ V}
    (h : IsCompl L₁ L₃) (L₂ : Submodule ℝ V) : _root_.QuadraticForm ℝ L₂ :=
  LinearMap.BilinMap.toQuadraticMap <| ω.toBilinForm.comp ((L₁.projection L₃ h).comp L₂.subtype)
    ((L₃.projection L₁ h.symm).comp L₂.subtype)

/-- Defining formula for `TauCeti.SymplecticForm.wallForm`. -/
theorem wallForm_def (ω : SymplecticForm V) {L₁ L₃ : Submodule ℝ V} (h : IsCompl L₁ L₃)
    (L₂ : Submodule ℝ V) : ω.wallForm h L₂ = LinearMap.BilinMap.toQuadraticMap
      (ω.toBilinForm.comp ((L₁.projection L₃ h).comp L₂.subtype)
        ((L₃.projection L₁ h.symm).comp L₂.subtype)) := rfl

/-- Evaluation of `wallForm` on `x₂ ∈ L₂`. -/
@[simp, grind =] theorem wallForm_apply (ω : SymplecticForm V) {L₁ L₃ : Submodule ℝ V}
    (h : IsCompl L₁ L₃) (L₂ : Submodule ℝ V) (x₂ : L₂) :
    ω.wallForm h L₂ x₂ = ω (L₁.projectionOnto L₃ h x₂) (L₃.projectionOnto L₁ h.symm x₂) := rfl

/-- Shearing identity `Q(y₁ + π₁ x₂, x₂, y₃ + π₃ x₂) = q(x₂) + ω(y₃, y₁)`. -/
theorem kashiwaraForm_shear_eq (ω : SymplecticForm V) {L₁ L₃ : Submodule ℝ V}
    (h₁ : ω.IsIsotropic L₁) (h₃ : ω.IsIsotropic L₃) (h : IsCompl L₁ L₃)
    (L₂ : Submodule ℝ V) (y₁ : L₁) (x₂ : L₂) (y₃ : L₃) :
    ω.kashiwaraForm L₁ L₂ L₃
        (y₁ + L₁.projectionOnto L₃ h x₂, x₂, y₃ + L₃.projectionOnto L₁ h.symm x₂) =
      ω.wallForm h L₂ x₂ + ω y₃ y₁ := by
  set u₁ : L₁ := L₁.projectionOnto L₃ h x₂; set u₃ : L₃ := L₃.projectionOnto L₁ h.symm x₂
  have hx₂ : (x₂ : V) = (u₁ : V) + (u₃ : V) :=
    (Submodule.projection_add_projection_eq_self h (x₂ : V)).symm
  rw [kashiwaraForm_apply, wallForm_apply]
  change ω ((y₁ : V) + u₁) x₂ + ω x₂ ((y₃ : V) + u₃) + ω ((y₃ : V) + u₃) ((y₁ : V) + u₁) =
    ω u₁ u₃ + ω y₃ y₁
  rw [hx₂]; simp only [map_add, LinearMap.add_apply]
  linarith [isIsotropic_iff.mp h₁ y₁ y₁.property u₁ u₁.property,
    isIsotropic_iff.mp h₃ u₃ u₃.property y₃ y₃.property,
    ω.self_eq_zero u₁, ω.self_eq_zero u₃, ω.neg_eq y₁ u₃, ω.neg_eq u₁ y₃, ω.neg_eq u₁ u₃]

end KashiwaraDefs

section WallSignatureAndCotangent
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- **Orthogonal direct-sum additivity** of `maslovTripleIndex` on `(V × W, ω ⊕ ω')`. -/
@[simp, grind =] theorem maslovTripleIndex_prod (ω : SymplecticForm V) (ω' : SymplecticForm W)
    (L₁ L₂ L₃ : Submodule ℝ V) (M₁ M₂ M₃ : Submodule ℝ W) :
    (ω.prod ω').maslovTripleIndex (L₁.prod M₁) (L₂.prod M₂) (L₃.prod M₃) =
      ω.maslovTripleIndex L₁ L₂ L₃ + ω'.maslovTripleIndex M₁ M₂ M₃ := by
  rw [maslovTripleIndex_def, maslovTripleIndex_def, maslovTripleIndex_def,
    ← QuadraticForm.signature_prod]
  exact QuadraticForm.signature_eq_of_equiv ⟨{
    toFun := fun x ↦ (((⟨x.1.val.1, x.1.property.1⟩, ⟨x.2.1.val.1, x.2.1.property.1⟩, ⟨x.2.2.val.1,
      x.2.2.property.1⟩),
      (⟨x.1.val.2, x.1.property.2⟩, ⟨x.2.1.val.2, x.2.1.property.2⟩, ⟨x.2.2.val.2,
        x.2.2.property.2⟩)))
    invFun := fun y ↦ (⟨(y.1.1.val, y.2.1.val), y.1.1.property, y.2.1.property⟩,
      ⟨(y.1.2.1.val, y.2.2.1.val), y.1.2.1.property, y.2.2.1.property⟩,
      ⟨(y.1.2.2.val, y.2.2.2.val), y.1.2.2.property, y.2.2.2.property⟩)
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl, map_app' := fun _ ↦ by
      simp only [QuadraticMap.prod_apply, kashiwaraForm_apply, prod_apply]; ring }⟩

/-- **Wall–Leray transverse reduction**: `τ_ω(L₁, L₂, L₃) = signature (ω.wallForm h L₂)`. -/
theorem maslovTripleIndex_eq_signature_wallForm (ω : SymplecticForm V) {L₁ L₃ : Submodule ℝ V}
    (h₁ : ω.IsIsotropic L₁) (h₃ : ω.IsIsotropic L₃) (h : IsCompl L₁ L₃) (L₂ : Submodule ℝ V) :
    ω.maslovTripleIndex L₁ L₂ L₃ = QuadraticForm.signature (ω.wallForm h L₂) := by
  let H : _root_.QuadraticForm ℝ (L₁ × L₃) := LinearMap.BilinMap.toQuadraticMap <|
    ω.toBilinForm.comp (L₃.subtype.comp (.snd ℝ L₁ L₃)) (L₁.subtype.comp (.fst ℝ L₁ L₃))
  have hequiv : QuadraticMap.Equivalent ((ω.wallForm h L₂).prod H)
      (ω.kashiwaraForm L₁ L₂ L₃) := ⟨{
    toFun := fun p ↦ (p.2.1 + L₁.projectionOnto L₃ h p.1, p.1,
      p.2.2 + L₃.projectionOnto L₁ h.symm p.1)
    invFun := fun q ↦ (q.2.1, (q.1 - L₁.projectionOnto L₃ h q.2.1,
      q.2.2 - L₃.projectionOnto L₁ h.symm q.2.1))
    map_add' := fun _ _ ↦ by refine Prod.ext (by simp; abel) (Prod.ext rfl (by simp; abel))
    map_smul' := fun _ _ ↦ by ext <;> simp
    left_inv := fun _ ↦ by ext <;> simp, right_inv := fun _ ↦ by ext <;> simp
    map_app' := fun p ↦ ω.kashiwaraForm_shear_eq h₁ h₃ h L₂ p.2.1 p.1 p.2.2 }⟩
  rw [maslovTripleIndex_def, ← QuadraticForm.signature_eq_of_equiv hequiv,
    QuadraticForm.signature_prod, QuadraticForm.signature_eq_zero_of_isCompl H
      LinearMap.isCompl_range_inl_inr
      (isTotallyIsotropic_iff.mpr <| by rintro _ ⟨y₁, rfl⟩; change ω (0 : V) y₁ = 0; simp)
      (isTotallyIsotropic_iff.mpr <| by rintro _ ⟨y₃, rfl⟩; change ω y₃ (0 : V) = 0; simp),
    add_zero]

private def graphLinearEquiv {U D : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup D]
    [Module ℝ D] (S : U →ₗ[ℝ] D) : U ≃ₗ[ℝ] S.graph :=
  { toFun w := ⟨(w, S w), by simp [LinearMap.mem_graph_iff]⟩, invFun p := p.val.1
    map_add' _ _ := by ext <;> simp
    map_smul' _ _ := by ext <;> simp, left_inv _ := rfl
    right_inv p :=
      Subtype.ext <| Prod.ext rfl ((LinearMap.mem_graph_iff S p.val).mp p.property).symm }

/-- **Cotangent graph formula**: for any linear `S : W →ₗ[ℝ] W*`, `τ(L₀, Γ_S, L_∞) = sgn(Q_S)`. -/
theorem maslovTripleIndex_cotangent_zero_graph_fiber (S : W →ₗ[ℝ] Module.Dual ℝ W) :
    (cotangentSymplecticForm (V := W)).maslovTripleIndex
      (cotangentZeroSection (V := W)) S.graph (cotangentFiber (V := W)) =
        QuadraticForm.signature (LinearMap.BilinMap.toQuadraticMap S) := by
  have hc : IsCompl (cotangentZeroSection (V := W)) (cotangentFiber (V := W)) :=
    ⟨Submodule.disjoint_def.mpr fun _ h0 hf ↦
      Prod.ext (mem_cotangentFiber_iff.mp hf) (mem_cotangentZeroSection_iff.mp h0),
      codisjoint_iff.mpr <| eq_top_iff.mpr fun x _ ↦
        Submodule.mem_sup.mpr ⟨(x.1, 0), by simp, (0, x.2), by simp, by ext <;> simp⟩⟩
  rw [(cotangentSymplecticForm (V := W)).maslovTripleIndex_eq_signature_wallForm
    isLagrangian_cotangentZeroSection.isIsotropic isLagrangian_cotangentFiber.isIsotropic hc]
  refine (QuadraticForm.signature_eq_of_equiv ⟨{
    toLinearEquiv := graphLinearEquiv S
    map_app' := fun w ↦ by
      have hm1 : ((w, (0 : Module.Dual ℝ W)) : W × Module.Dual ℝ W) ∈ cotangentZeroSection :=
        mem_cotangentZeroSection_iff.mpr rfl
      have hm3 : (((0 : W), S w) : W × Module.Dual ℝ W) ∈ cotangentFiber :=
        mem_cotangentFiber_iff.mpr rfl
      have hsp : ((w, S w) : W × Module.Dual ℝ W) = (w, 0) + (0, S w) := by ext <;> simp
      change cotangentSymplecticForm (cotangentZeroSection.projection cotangentFiber hc (w, S w))
        (cotangentFiber.projection cotangentZeroSection hc.symm (w, S w)) = S w w
      rw [hsp, map_add, map_add, Submodule.projection_apply_of_mem_left hc hm1,
        Submodule.projection_apply_of_mem_right hc hm3,
        Submodule.projection_apply_of_mem_right hc.symm hm1,
        Submodule.projection_apply_of_mem_left hc.symm hm3, add_zero, zero_add,
        cotangentSymplecticForm_apply]; simp }⟩).symm

/-- **Cotangent two-graph formula**: `τ_{ω_can}(Γ_{S₁}, Γ_{S₂}, L_∞) = signature (S₂ - S₁)`. -/
theorem maslovTripleIndex_cotangent_graph_graph_fiber {S₁ S₂ : W →ₗ[ℝ] Module.Dual ℝ W}
    (hS₁ : ∀ u v, S₁ u v = S₁ v u) :
    (cotangentSymplecticForm (V := W)).maslovTripleIndex
      S₁.graph S₂.graph (cotangentFiber (V := W)) =
        QuadraticForm.signature (LinearMap.BilinMap.toQuadraticMap (S₂ - S₁)) := by
  let ψ : (W × Module.Dual ℝ W) ≃ₗ[ℝ] (W × Module.Dual ℝ W) :=
    { toFun := fun p ↦ (p.1, p.2 - S₁ p.1), invFun := fun q ↦ (q.1, q.2 + S₁ q.1)
      map_add' := fun _ _ ↦ Prod.ext rfl (by simp; abel)
      map_smul' := fun _ _ ↦ by ext <;> simp [smul_sub]
      left_inv := fun _ ↦ by ext <;> simp, right_inv := fun _ ↦ by ext <;> simp }
  have hψ : IsSymplectomorphism (cotangentSymplecticForm (V := W)) _ ψ :=
    isSymplectomorphism_iff.mpr fun ⟨u, α⟩ ⟨v, β⟩ ↦ by
      rw [cotangentSymplecticForm_apply, cotangentSymplecticForm_apply]
      change (β - S₁ v) u - (α - S₁ u) v = β u - α v
      simp only [LinearMap.sub_apply]; linarith [hS₁ u v]
  have hψa (p : W × Module.Dual ℝ W) : ψ.toLinearMap p = (p.1, p.2 - S₁ p.1) := rfl
  have hm₁ : S₁.graph.map ψ.toLinearMap = cotangentZeroSection (V := W) := by
    ext ⟨w, α⟩; simp only [Submodule.mem_map, Prod.exists, LinearMap.mem_graph_iff,
      mem_cotangentZeroSection_iff, hψa, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, hβ, _, hα⟩ ↦ by rw [← hα, hβ, sub_self],
      fun hα ↦ ⟨w, S₁ w, rfl, rfl, by rw [hα, sub_self]⟩⟩
  have hm₂ : S₂.graph.map ψ.toLinearMap = (S₂ - S₁).graph := by
    ext ⟨w, α⟩; simp only [Submodule.mem_map, Prod.exists, LinearMap.mem_graph_iff,
      LinearMap.sub_apply, hψa, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, hβ, hw, hα⟩ ↦ by rw [← hα, ← hw, hβ], fun hα ↦ ⟨w, S₂ w, rfl, rfl, hα.symm⟩⟩
  have hm₃ : (cotangentFiber (V := W)).map ψ.toLinearMap = cotangentFiber (V := W) := by
    ext ⟨w, α⟩; simp only [Submodule.mem_map, Prod.exists, mem_cotangentFiber_iff, hψa,
      Prod.mk.injEq]
    exact ⟨fun ⟨_, _, hu, hw, _⟩ ↦ hw ▸ hu, fun hw ↦ ⟨0, α, rfl, hw.symm, by simp⟩⟩
  rw [← hψ.maslovTripleIndex_map S₁.graph S₂.graph (cotangentFiber (V := W)),
    hm₁, hm₂, hm₃, maslovTripleIndex_cotangent_zero_graph_fiber]

/-- **Coisotropic reduction invariance** of `maslovTripleIndex` along `U` when `L₃` is isotropic,
`U^ω ≤ L₁ ⊓ L₃`, `L₁ ≤ U`, and `L₃ ≤ U` (hence `U` is automatically coisotropic). -/
theorem maslovTripleIndex_reduction (ω : SymplecticForm V) {L₁ L₂ L₃ U : Submodule ℝ V}
    (h₃ : ω.IsIsotropic L₃) (horth : ω.orthogonal U ≤ L₁ ⊓ L₃) (hL₁U : L₁ ≤ U) (hL₃U : L₃ ≤ U) :
    let q := (LinearMap.ker (ω.toBilinForm.restrict U)).mkQ
    ω.maslovTripleIndex L₁ L₂ L₃ =
      (ω.reduction U).maslovTripleIndex ((L₁.comap U.subtype).map q)
        ((L₂.comap U.subtype).map q) ((L₃.comap U.subtype).map q) := by
  intro q; set Q := ω.kashiwaraForm L₁ L₂ L₃
  let embN : ↥(ω.orthogonal U) →ₗ[ℝ] L₁ × L₂ × L₃ :=
    (Submodule.inclusion (horth.trans inf_le_left)).prod 0
  set N : Submodule ℝ (L₁ × L₂ × L₃) := LinearMap.range embN
  have hN_iso : Q.IsTotallyIsotropic N := isTotallyIsotropic_iff.mpr <| by
    rintro _ ⟨z, rfl⟩; change ω z.val (0 : V) + ω (0 : V) (0 : V) + ω (0 : V) z.val = 0; simp
  have hpolN (z : ↥(ω.orthogonal U)) (y : L₁ × L₂ × L₃) :
      QuadraticMap.polar Q (embN z) y = ω z.val y.2.1.val := by
    rw [polar_kashiwaraForm]
    change ω (z.val - 0) y.2.1.val + ω (0 - z.val) y.2.2.val + ω (0 - 0) y.1.val = ω z.val y.2.1.val
    simp [isIsotropic_iff.mp h₃ z.val
      ((horth.trans inf_le_right) z.property) y.2.2.val y.2.2.property]
  let O := LinearMap.BilinForm.orthogonal Q.polarBilin N
  have hmemO (y : L₁ × L₂ × L₃) : y ∈ O ↔ (y.2.1 : V) ∈ U := by
    refine ⟨fun hy ↦ ?_, fun hyU ↦ LinearMap.BilinForm.mem_orthogonal_iff.mpr ?_⟩
    · rw [← ω.orthogonal_orthogonal U, mem_orthogonal_iff]; intro z hz
      simpa only [QuadraticMap.polarBilin_apply_apply, hpolN] using hy (embN ⟨z, hz⟩) ⟨⟨z, hz⟩, rfl⟩
    · rintro _ ⟨z, rfl⟩
      rw [QuadraticMap.polarBilin_apply_apply,
        hpolN]; exact (mem_orthogonal_iff'.mp z.property) _ hyU
  set L₁' := (L₁.comap U.subtype).map q; set L₂' := (L₂.comap U.subtype).map q
  set L₃' := (L₃.comap U.subtype).map q
  let p₁ : L₁ →ₗ[ℝ] L₁' :=
    (q.comp (Submodule.inclusion hL₁U)).codRestrict L₁' fun x ↦ ⟨⟨x.val, hL₁U x.property⟩,
      x.property, rfl⟩
  let p₂ : ↥(L₂.comap U.subtype) →ₗ[ℝ] L₂' :=
    (q.comp (L₂.comap U.subtype).subtype).codRestrict L₂' fun x ↦ ⟨x.val, x.property, rfl⟩
  let p₃ : L₃ →ₗ[ℝ] L₃' :=
    (q.comp (Submodule.inclusion hL₃U)).codRestrict L₃' fun x ↦ ⟨⟨x.val, hL₃U x.property⟩,
      x.property, rfl⟩
  let midO : O →ₗ[ℝ] ↥(L₂.comap U.subtype) :=
    { toFun y := ⟨⟨y.val.2.1.val, (hmemO y.val).mp y.property⟩, y.val.2.1.property⟩, map_add' _ _ :=
      rfl
      map_smul' _ _ := rfl }
  let projO : O →ₗ[ℝ] L₁' × L₂' × L₃' :=
    (p₁.comp ((LinearMap.fst ℝ L₁ (L₂ × L₃)).comp O.subtype)).prod ((p₂.comp midO).prod
      (p₃.comp ((LinearMap.snd ℝ L₂ L₃).comp ((LinearMap.snd ℝ L₁ (L₂ × L₃)).comp O.subtype))))
  have hprojO_surj : Function.Surjective projO := by
    rintro ⟨⟨_, ⟨u₁, hu₁, rfl⟩⟩, ⟨_, ⟨u₂, hu₂, rfl⟩⟩, ⟨_, ⟨u₃, hu₃, rfl⟩⟩⟩
    exact ⟨⟨(⟨u₁.val, hu₁⟩, ⟨u₂.val, hu₂⟩, ⟨u₃.val, hu₃⟩), (hmemO _).mpr u₂.property⟩,
      by ext <;> rfl⟩
  rw [maslovTripleIndex_def, maslovTripleIndex_def,
    ← QuadraticForm.signature_restrict_orthogonal_eq Q hN_iso]
  refine QuadraticForm.signature_eq_of_comp_surjective projO hprojO_surj fun y ↦ ?_
  rw [kashiwaraForm_apply, QuadraticMap.restrict_apply, kashiwaraForm_apply]
  change ω.reduction U (q ⟨y.val.1.val, hL₁U y.val.1.property⟩) (q ⟨y.val.2.1.val,
    (hmemO y.val).mp y.property⟩) +
      ω.reduction U (q ⟨y.val.2.1.val, (hmemO y.val).mp y.property⟩) (q ⟨y.val.2.2.val,
        hL₃U y.val.2.2.property⟩) +
      ω.reduction U (q ⟨y.val.2.2.val, hL₃U y.val.2.2.property⟩) (q ⟨y.val.1.val,
        hL₁U y.val.1.property⟩) = _
  simp only [q, Submodule.mkQ_apply, reduction_mk]

end WallSignatureAndCotangent

section CocycleAndBounds

private theorem cotangent_cocycle_graphs {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {B C : W →ₗ[ℝ] Module.Dual ℝ W}
    (hB : ∀ u v, B u v = B v u) (hC : ∀ u v, C u v = C v u) :
    (cotangentSymplecticForm (V := W)).maslovTripleIndex
        (cotangentZeroSection (V := W)) B.graph C.graph =
      QuadraticForm.signature (LinearMap.BilinMap.toQuadraticMap B) -
        QuadraticForm.signature (LinearMap.BilinMap.toQuadraticMap C) +
        QuadraticForm.signature (LinearMap.BilinMap.toQuadraticMap (C - B)) := by
  let e₀ : W ≃ₗ[ℝ] cotangentZeroSection (V := W) := (graphLinearEquiv 0).trans
    (LinearEquiv.ofEq _ _ <| by ext ⟨w, α⟩; simp [LinearMap.mem_graph_iff])
  let mix : (W × W × W) ≃ₗ[ℝ] (W × W × W) :=
    { toFun := fun p ↦ (p.1 + p.2.1, p.1 + p.2.2, p.2.1 + p.2.2)
      invFun := fun q ↦ (((2 : ℝ)⁻¹) • (q.1 + q.2.1 - q.2.2),
        ((2 : ℝ)⁻¹) • (q.1 - q.2.1 + q.2.2), ((2 : ℝ)⁻¹) • (-q.1 + q.2.1 + q.2.2))
      map_add' := fun _ _ ↦ Prod.ext (by simp; abel) (Prod.ext (by simp; abel) (by simp; abel))
      map_smul' := fun _ _ ↦ Prod.ext (by simp [smul_add])
        (Prod.ext (by simp [smul_add]) (by simp [smul_add]))
      left_inv := fun _ ↦ by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> module
      right_inv := fun _ ↦ by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> module }
  have hequiv : QuadraticMap.Equivalent ((LinearMap.BilinMap.toQuadraticMap B).prod
      ((-LinearMap.BilinMap.toQuadraticMap C).prod (LinearMap.BilinMap.toQuadraticMap (C - B))))
      ((cotangentSymplecticForm (V := W)).kashiwaraForm
        (cotangentZeroSection (V := W)) B.graph C.graph) := ⟨{
    toLinearEquiv := mix.trans (e₀.prodCongr ((graphLinearEquiv B).prodCongr (graphLinearEquiv C)))
    map_app' := fun ⟨y, z, w⟩ ↦ by
      change cotangentSymplecticForm (y + z, 0) (y + w, B (y + w)) +
          cotangentSymplecticForm (y + w, B (y + w)) (z + w, C (z + w)) +
          cotangentSymplecticForm (z + w, C (z + w)) (y + z, 0) =
        B y y + (-C z z + (C - B) w w)
      simp only [cotangentSymplecticForm_apply, map_add, LinearMap.add_apply,
        LinearMap.zero_apply, LinearMap.sub_apply]
      linarith [hB y z, hB y w, hB z w, hC y z, hC y w, hC z w] }⟩
  rw [maslovTripleIndex_def, ← QuadraticForm.signature_eq_of_equiv hequiv,
    QuadraticForm.signature_prod, QuadraticForm.signature_prod, QuadraticForm.signature_neg]; ring

private lemma exists_eq_graph_of_isCompl_cotangentFiber {W : Type*} [AddCommGroup W] [Module ℝ W]
    {L : Submodule ℝ (W × Module.Dual ℝ W)}
    (hLag : (cotangentSymplecticForm (V := W)).IsLagrangian L)
    (hCompl : IsCompl L (cotangentFiber (V := W))) :
    ∃ A : W →ₗ[ℝ] Module.Dual ℝ W, (∀ u v, A u v = A v u) ∧ L = A.graph := by
  obtain ⟨A, rfl⟩ := Submodule.exists_eq_graph (G := L)
    ⟨fun u v huv ↦ Subtype.ext <| sub_eq_zero.mp <| Submodule.disjoint_def.mp hCompl.disjoint _
      (u - v).property (mem_cotangentFiber_iff.mpr (sub_eq_zero.mpr huv)), fun w ↦ by
      obtain ⟨y, hy, z, hz, hyz⟩ :=
        Submodule.mem_sup.mp (hCompl.sup_eq_top ▸ Submodule.mem_top (x := (w, 0)))
      have hz1 : z.1 = 0 := mem_cotangentFiber_iff.mp hz
      exact ⟨⟨y, hy⟩, by simpa [Function.comp_apply, hz1] using congrArg Prod.fst hyz⟩⟩
  exact ⟨A, isLagrangian_cotangent_graph_iff.mp hLag, rfl⟩

private theorem cocycle_of_isCompl {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) {L₁ L₂ L₃ M : Submodule ℝ V}
    (h₁ : ω.IsLagrangian L₁) (h₂ : ω.IsLagrangian L₂) (h₃ : ω.IsLagrangian L₃)
    (hM : ω.IsLagrangian M) (hc₁ : IsCompl L₁ M) (hc₂ : IsCompl L₂ M) (hc₃ : IsCompl L₃ M) :
    ω.maslovTripleIndex L₂ L₃ M - ω.maslovTripleIndex L₁ L₃ M +
      ω.maslovTripleIndex L₁ L₂ M - ω.maslovTripleIndex L₁ L₂ L₃ = 0 := by
  have hinj : Function.Injective (ω.toBilinForm.flip.compl₁₂ M.subtype L₁.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro y hy
    have hy_orth : (y : V) ∈ ω.orthogonal L₁ :=
      mem_orthogonal_iff.mpr fun x hx ↦ LinearMap.congr_fun (LinearMap.mem_ker.mp hy) ⟨x, hx⟩
    have hmem : (y : V) ∈ L₁ ⊓ M := ⟨isCoisotropic_iff_le.mp h₁.isCoisotropic hy_orth, y.property⟩
    rw [hc₁.inf_eq_bot, Submodule.mem_bot] at hmem; exact Subtype.ext hmem
  have hdim : finrank ℝ M = finrank ℝ (Module.Dual ℝ L₁) := by
    have h1 := h₁.two_mul_finrank; have h2 := hM.two_mul_finrank
    rw [Subspace.dual_finrank_eq]; omega
  let dEq : M ≃ₗ[ℝ] Module.Dual ℝ L₁ := LinearEquiv.ofBijective _
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  have hdEq_symm (x : L₁) (α : Module.Dual ℝ L₁) : ω x (dEq.symm α : V) = α x :=
    LinearMap.congr_fun (dEq.apply_symm_apply α) x
  let e : (L₁ × Module.Dual ℝ L₁) ≃ₗ[ℝ] V :=
    ((LinearEquiv.refl ℝ L₁).prodCongr dEq.symm).trans (Submodule.prodEquivOfIsCompl L₁ M hc₁)
  have he_apply (p : L₁ × Module.Dual ℝ L₁) : e p = (p.1 : V) + (dEq.symm p.2 : V) := rfl
  have he_symp : IsSymplectomorphism (cotangentSymplecticForm (V := L₁)) ω e :=
    isSymplectomorphism_iff.mpr fun ⟨x, α⟩ ⟨y, β⟩ ↦ by
      rw [he_apply, he_apply, cotangentSymplecticForm_apply]
      simp only [map_add, LinearMap.add_apply,
        h₁.symplecticForm_apply_eq_zero x.property y.property,
        hM.symplecticForm_apply_eq_zero (dEq.symm α).property (dEq.symm β).property, hdEq_symm x β]
      linarith [hdEq_symm y α, ω.neg_eq (y : V) (dEq.symm α : V)]
  have hmap₁ : L₁.map e.symm.toLinearMap = cotangentZeroSection (V := L₁) := by
    ext ⟨x, α⟩; simp only [Submodule.mem_map, mem_cotangentZeroSection_iff,
      LinearEquiv.coe_toLinearMap]
    refine ⟨fun ⟨v, hv, hve⟩ ↦ (map_eq_zero_iff dEq.symm dEq.symm.injective).mp <| Subtype.ext ?_,
      fun hα ↦ ⟨x, x.property, e.symm_apply_eq.mpr (by simp [he_apply, hα])⟩⟩
    have hv' : v = (x : V) + dEq.symm α := by
      simpa [he_apply] using (e.eq_symm_apply.mp hve.symm).symm
    exact Submodule.disjoint_def.mp hc₁.disjoint _
      (by rw [show (dEq.symm α : V) = v - x by rw [hv']; abel]; exact L₁.sub_mem hv x.property)
      (dEq.symm α).property
  have hmapM : M.map e.symm.toLinearMap = cotangentFiber (V := L₁) := by
    ext ⟨x, α⟩; simp only [Submodule.mem_map, mem_cotangentFiber_iff, LinearEquiv.coe_toLinearMap]
    refine ⟨fun ⟨v, hv, hve⟩ ↦ Subtype.ext ?_,
      fun hx ↦ ⟨dEq.symm α, (dEq.symm α).property, e.symm_apply_eq.mpr (by simp [he_apply, hx])⟩⟩
    have hv' : v = (x : V) + dEq.symm α := by
      simpa [he_apply] using (e.eq_symm_apply.mp hve.symm).symm
    exact Submodule.disjoint_def.mp hc₁.disjoint _ x.property
      (by rw [show (x : V) =
        v - dEq.symm α by rw [hv']; abel]; exact M.sub_mem hv (dEq.symm α).property)
  have htr_eq := isSymplectomorphism_iff_transport_eq.mp he_symp.symm
  obtain ⟨B, hB, hB_eq⟩ := exists_eq_graph_of_isCompl_cotangentFiber
    (htr_eq ▸ h₂.map_transport (e := e.symm))
    (hmapM ▸ (Submodule.orderIsoMapComap e.symm).isCompl_iff.mp hc₂)
  obtain ⟨C, hC, hC_eq⟩ := exists_eq_graph_of_isCompl_cotangentFiber
    (htr_eq ▸ h₃.map_transport (e := e.symm))
    (hmapM ▸ (Submodule.orderIsoMapComap e.symm).isCompl_iff.mp hc₃)
  rw [← he_symp.symm.maslovTripleIndex_map L₂ L₃ M, ← he_symp.symm.maslovTripleIndex_map L₁ L₃ M,
    ← he_symp.symm.maslovTripleIndex_map L₁ L₂ M, ← he_symp.symm.maslovTripleIndex_map L₁ L₂ L₃,
    hmap₁, hmapM, hB_eq, hC_eq, maslovTripleIndex_cotangent_graph_graph_fiber hB,
    maslovTripleIndex_cotangent_zero_graph_fiber C, maslovTripleIndex_cotangent_zero_graph_fiber B,
    cotangent_cocycle_graphs hB hC]; ring

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **Kashiwara–Lion–Vergne Four-Lagrangian Cocycle Theorem**:
`τ_ω(L₂, L₃, L₄) - τ_ω(L₁, L₃, L₄) + τ_ω(L₁, L₂, L₄) - τ_ω(L₁, L₂, L₃) = 0`. -/
theorem maslovTripleIndex_cocycle (ω : SymplecticForm V) {L₁ L₂ L₃ L₄ : Submodule ℝ V}
    (h₁ : ω.IsLagrangian L₁) (h₂ : ω.IsLagrangian L₂) (h₃ : ω.IsLagrangian L₃)
    (h₄ : ω.IsLagrangian L₄) : ω.maslovTripleIndex L₂ L₃ L₄ - ω.maslovTripleIndex L₁ L₃ L₄ +
      ω.maslovTripleIndex L₁ L₂ L₄ - ω.maslovTripleIndex L₁ L₂ L₃ = 0 := by
  obtain ⟨M, hM, c₁, c₂, c₃, c₄⟩ := ω.exists_isLagrangian_isCompl₄ h₁ h₂ h₃ h₄
  linarith [cocycle_of_isCompl ω h₁ h₂ h₃ hM c₁ c₂ c₃, cocycle_of_isCompl ω h₁ h₂ h₄ hM c₁ c₂ c₄,
    cocycle_of_isCompl ω h₁ h₃ h₄ hM c₁ c₃ c₄, cocycle_of_isCompl ω h₂ h₃ h₄ hM c₂ c₃ c₄]

/-- **Sharp dimension bound**: `2 * |τ_ω(L₁, L₂, L₃)| ≤ finrank ℝ V` for Lagrangian `L₁, L₂, L₃`. -/
theorem two_mul_abs_maslovTripleIndex_le_finrank (ω : SymplecticForm V) {L₁ L₂ L₃ : Submodule ℝ V}
    (h₁ : ω.IsLagrangian L₁) (h₂ : ω.IsLagrangian L₂) (h₃ : ω.IsLagrangian L₃) :
    2 * |ω.maslovTripleIndex L₁ L₂ L₃| ≤ finrank ℝ V := by
  set U : Submodule ℝ V := L₁ ⊔ L₃
  have hU_orth : ω.orthogonal U = L₁ ⊓ L₃ := by
    rw [← ω.orthogonal_orthogonal (L₁ ⊓ L₃), ω.orthogonal_inf L₁ L₃,
      le_antisymm (isCoisotropic_iff_le.mp h₁.isCoisotropic) (isIsotropic_iff_le.mp h₁.isIsotropic),
      le_antisymm (isCoisotropic_iff_le.mp h₃.isCoisotropic) (isIsotropic_iff_le.mp h₃.isIsotropic)]
  have hU_coiso : ω.IsCoisotropic U :=
    isCoisotropic_iff_le.mpr (hU_orth.le.trans (inf_le_left.trans le_sup_left))
  let q := (LinearMap.ker (ω.toBilinForm.restrict U)).mkQ
  have hred := ω.maslovTripleIndex_reduction (L₁ := L₁) (L₂ := L₂) h₃.isIsotropic
    hU_orth.le le_sup_left le_sup_right; dsimp only at hred
  let L₁' := (L₁.comap U.subtype).map q; let L₂' := (L₂.comap U.subtype).map q
  let L₃' := (L₃.comap U.subtype).map q
  have hcompl' : IsCompl L₁' L₃' := by
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    · rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₃, hu₃, heq⟩
      have hdiff := hU_orth ▸ ReducedSpace.mk_eq_mk_iff.mp heq.symm
      have hu₁L₃ : (u₁ : V) ∈ L₃ := by
        rw [show (u₁ : V) = ((u₁ : V) - u₃) + u₃ by abel]; exact L₃.add_mem hdiff.2 hu₃
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        ((mem_ker_restrict_iff ω U).mpr (hU_orth.symm ▸ ⟨hu₁, hu₁L₃⟩))
    · intro x _; induction x using Submodule.Quotient.induction_on with | H u =>
      obtain ⟨x₁, hx₁, x₃, hx₃, hsum⟩ := Submodule.mem_sup.mp u.property
      have hx₁U : x₁ ∈ U := Submodule.mem_sup_left hx₁
      have hx₃U : x₃ ∈ U := Submodule.mem_sup_right hx₃
      rw [show u = ⟨x₁, hx₁U⟩ + ⟨x₃, hx₃U⟩ from Subtype.ext hsum.symm, Submodule.Quotient.mk_add]
      exact Submodule.add_mem_sup ⟨⟨x₁, hx₁U⟩, hx₁, rfl⟩ ⟨⟨x₃, hx₃U⟩, hx₃, rfl⟩
  rw [hred, (ω.reduction U).maslovTripleIndex_eq_signature_wallForm
    (h₁.reduction_map hU_coiso).isIsotropic (h₃.reduction_map hU_coiso).isIsotropic hcompl' L₂']
  have hbound := QuadraticForm.abs_signature_le_finrank ((ω.reduction U).wallForm hcompl' L₂')
  have hL₂'_dim : 2 * finrank ℝ L₂' = finrank ℝ (ω.ReducedSpace U) :=
    (h₂.reduction_map hU_coiso).two_mul_finrank
  have h2le : 2 * finrank ℝ L₂' ≤ finrank ℝ V := by
    have h1 := hU_coiso.finrank_reducedSpace_add_finrank; have h2 := Submodule.finrank_le U; omega
  have h2leZ : (2 * finrank ℝ L₂' : ℤ) ≤ finrank ℝ V := by exact_mod_cast h2le
  linarith

/-- Half-dimension bound `|τ_ω(L₁, L₂, L₃)| ≤ n` when `finrank ℝ V = 2 * n`. -/
theorem abs_maslovTripleIndex_le_of_finrank_eq_two_mul (ω : SymplecticForm V) {n : ℕ}
    (hV : finrank ℝ V = 2 * n) {L₁ L₂ L₃ : Submodule ℝ V}
    (h₁ : ω.IsLagrangian L₁) (h₂ : ω.IsLagrangian L₂) (h₃ : ω.IsLagrangian L₃) :
    |ω.maslovTripleIndex L₁ L₂ L₃| ≤ n := by
  have h := ω.two_mul_abs_maslovTripleIndex_le_finrank h₁ h₂ h₃; rw [hV] at h; omega

end CocycleAndBounds

/-- Positive plane witness (`n = 1`): `(L₀, Γ_{id}, L_∞)` on `ℝ × ℝ*` has Maslov index `1`. -/
theorem maslovTripleIndex_cotangent_real_pos_one :
    (cotangentSymplecticForm (V := ℝ)).maslovTripleIndex
      (cotangentZeroSection (V := ℝ)) (LinearMap.mul ℝ ℝ).graph (cotangentFiber (V := ℝ)) = 1 := by
  rw [maslovTripleIndex_cotangent_zero_graph_fiber]
  let w : Fin 1 → ℝ := fun _ ↦ 1
  rw [QuadraticForm.signature_eq_of_equiv (Q' := QuadraticMap.weightedSumSquares ℝ w) ⟨{
    toFun := fun x _ ↦ x, invFun := fun f ↦ f 0, map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl
    right_inv := fun f ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]
    map_app' := fun _ ↦ by simp [w, QuadraticMap.weightedSumSquares_apply] }⟩,
    QuadraticForm.signature_def, QuadraticForm.sigPos_weightedSumSquares,
    QuadraticForm.sigNeg_weightedSumSquares]
  rw [show {i : Fin 1 | 0 < w i} = Set.univ by ext; simp [w],
    show {i : Fin 1 | w i < 0} = ∅ by ext; simp [w]]; simp

/-- Negative plane witness (`n = 1`): `(L₀, Γ_{-id}, L_∞)` on `ℝ × ℝ*` has Maslov index `-1`. -/
theorem maslovTripleIndex_cotangent_real_neg_one :
    (cotangentSymplecticForm (V := ℝ)).maslovTripleIndex (cotangentZeroSection (V := ℝ))
      (-(LinearMap.mul ℝ ℝ)).graph (cotangentFiber (V := ℝ)) = -1 := by
  have hpos := maslovTripleIndex_cotangent_real_pos_one
  rw [maslovTripleIndex_cotangent_zero_graph_fiber] at hpos ⊢
  rw [show LinearMap.BilinMap.toQuadraticMap (-(LinearMap.mul ℝ ℝ)) =
    -(LinearMap.BilinMap.toQuadraticMap (LinearMap.mul ℝ ℝ)) by ext; simp,
    QuadraticForm.signature_neg, hpos]

/-- Zero plane witness (`n = 1`): `(L₀, L₀, L_∞)` on `ℝ × ℝ*` has Maslov index `0`. -/
theorem maslovTripleIndex_cotangent_real_zero :
    (cotangentSymplecticForm (V := ℝ)).maslovTripleIndex (cotangentZeroSection (V := ℝ))
      (cotangentZeroSection (V := ℝ)) (cotangentFiber (V := ℝ)) = 0 :=
  maslovTripleIndex_self₁₂ _ _ _

/-- Combined non-vacuity and sharpness witness on `ℝ × Module.Dual ℝ ℝ` realizing `1`, `-1`, `0`. -/
theorem exists_isLagrangian_maslovTripleIndex_cotangent_real :
    ∃ L₀ L₁ L₂ L₃ : Submodule ℝ (ℝ × Module.Dual ℝ ℝ),
      (cotangentSymplecticForm (V := ℝ)).IsLagrangian L₀ ∧
      (cotangentSymplecticForm (V := ℝ)).IsLagrangian L₁ ∧
      (cotangentSymplecticForm (V := ℝ)).IsLagrangian L₂ ∧
      (cotangentSymplecticForm (V := ℝ)).IsLagrangian L₃ ∧
      (cotangentSymplecticForm (V := ℝ)).maslovTripleIndex L₀ L₁ L₃ = 1 ∧
      (cotangentSymplecticForm (V := ℝ)).maslovTripleIndex L₀ L₂ L₃ = -1 ∧
      (cotangentSymplecticForm (V := ℝ)).maslovTripleIndex L₀ L₀ L₃ = 0 :=
  ⟨cotangentZeroSection (V := ℝ), (LinearMap.mul ℝ ℝ).graph, (-(LinearMap.mul ℝ ℝ)).graph,
    cotangentFiber (V := ℝ), isLagrangian_cotangentZeroSection,
    isLagrangian_cotangent_graph_iff.mpr mul_comm,
    isLagrangian_cotangent_graph_iff.mpr fun _ _ ↦ by simp [mul_comm], isLagrangian_cotangentFiber,
    maslovTripleIndex_cotangent_real_pos_one, maslovTripleIndex_cotangent_real_neg_one,
    maslovTripleIndex_cotangent_real_zero⟩

end TauCeti.SymplecticForm
