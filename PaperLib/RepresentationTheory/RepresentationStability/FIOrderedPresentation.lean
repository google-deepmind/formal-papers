module

public import PaperLib.RepresentationTheory.RepresentationStability.FIOrderedModule
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finite Presentation and Two-Step Exactness for $\mathrm{FI}_{d,o}$-Modules

Generation degree, finite generation, finite presentation, Schanuel presentation independence
over Noetherian rings, and two-step exactness bridging insertion relations with kernel generation
for $\mathrm{FI}_{d,o}$-modules.

## Main declarations

* `FIOrderedModule.IsGeneratedInDegreeLE`, `FIOrderedModule.stepInsertMap`,
  `FIOrderedModule.isGeneratedInDegreeLE_iff_step_span`, `FIOrderedModule.IsFinitelyGenerated`,
  `FIOrderedModule.isFinitelyGenerated_iff_finite_and_generatedInDegreeLE`,
  `FIOrderedModule.IsFinitelyPresented`, `FIOrderedModule.IsPresentedInDegreeLE`,
  `FIOrderedModule.IsPresentedInDegreeLE.mono`,
  `FIOrderedModule.ker_isFinitelyGenerated_of_isFinitelyPresented`,
  `FIOrderedModule.exists_finitePresentation_of_isFinitelyPresented`:
  generation degree, finite generation, finite presentation, and Schanuel presentation
  independence over Noetherian commutative rings.
* `FIOrderedModule.twoStepRelMap`, `FIOrderedModule.stepInsertMap_comp_twoStepRelMap`,
  `FIOrderedModule.surjective_stepInsertMap_freeModOfFB`,
  `FIOrderedModule.ker_stepInsertMap_freeModOfFB_eq_range_twoStepRelMap`,
  `FIOrderedModule.stepInsertQuotMap`, `FIOrderedModule.kerStepInsertQuotMapEquiv`,
  `FIOrderedModule.ker_isGeneratedInDegreeLE_of_ker_stepInsertQuotMap_eq_bot`,
  `FIOrderedModule.isPresentedInDegreeLE_of_ker_stepInsertQuotMap_eq_bot`,
  `FIOrderedModule.not_ker_isGeneratedInDegreeLE_of_ker_stepInsertQuotMap_ne_bot`,
  `FIOrderedModule.not_isFinitelyPresented_of_frequently_ker_stepInsertQuotMap_ne_bot`:
  two-step exactness on free $\mathrm{FI}_{d,o}$-modules and the snake-lemma presentation bridge.

## References

* Nicholas Wawrykow, *Homology Generators and Relations for the Ordered Configuration Space of a
  Star Graph*, arXiv:2401.13821 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped DirectSum

universe u v w z

namespace RepresentationStability

private lemma span_map_le_span {R : Type u} [CommRing R] {A : Type v} {B : Type w}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (L : A →ₗ[R] B) {s : Set A} {t : Set B} (hs : Submodule.span R s = ⊤)
    (h : ∀ a ∈ s, L a ∈ t) (x : A) : L x ∈ Submodule.span R t :=
  Submodule.span_induction (p := fun y _ ↦ L y ∈ Submodule.span R t)
    (fun _ ha ↦ Submodule.subset_span (h _ ha)) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) (by rw [hs]; trivial)

namespace FIOrderedModule

/-! ### Generation, Finite Presentation, and Presentation Independence -/

section Presentation
variable {R : Type u} [CommRing R] {d : ℕ}

/-- An $\mathrm{FI}_{d,o}$-module $U$ is generated in degree $\le m$. -/
@[expose] def IsGeneratedInDegreeLE (U : FIOrderedModule.{u, v} R d) (m : ℕ) : Prop :=
  ∀ n, Submodule.span R
    {y : U.obj n | ∃ k ≤ m, ∃ (f : FIOrderedHom d k n) (x : U.obj k), U.map f x = y} = ⊤

lemma IsGeneratedInDegreeLE.mono {U : FIOrderedModule.{u, v} R d} {m₁ m₂ : ℕ}
    (h : U.IsGeneratedInDegreeLE m₁) (hle : m₁ ≤ m₂) : U.IsGeneratedInDegreeLE m₂ := fun n ↦
  top_unique <| (h n).symm.le.trans <| Submodule.span_mono fun _ ⟨k, hkm, f, x, hxy⟩ ↦
    ⟨k, hkm.trans hle, f, x, hxy⟩

/-- The one-step insertion map $\bigoplus_{(i, j) \in [n+1] \times [d]} U_n \to U_{n+1}$. -/
@[expose] noncomputable def stepInsertMap (U : FIOrderedModule.{u, v} R d) (n : ℕ) :
    (Fin (n + 1) × Fin d →₀ U.obj n) →ₗ[R] U.obj (n + 1) :=
  Finsupp.lsum R fun p : Fin (n + 1) × Fin d ↦ U.map (FIOrderedHom.insertAt n p.1 p.2)

@[simp, grind =] lemma stepInsertMap_single (U : FIOrderedModule.{u, v} R d) (n : ℕ)
    (i : Fin (n + 1)) (j : Fin d) (x : U.obj n) :
    stepInsertMap U n (Finsupp.single (i, j) x) = U.map (FIOrderedHom.insertAt n i j) x := by
  simp [stepInsertMap]

/-- Characterization of generation degree via surjectivity of `stepInsertMap`. -/
theorem isGeneratedInDegreeLE_iff_step_span (U : FIOrderedModule.{u, v} R d) (m : ℕ) :
    U.IsGeneratedInDegreeLE m ↔ ∀ n ≥ m, Function.Surjective (stepInsertMap U n) := by
  refine ⟨fun h n hn ↦ ?_, fun h n ↦ ?_⟩
  · rw [← LinearMap.range_eq_top]
    refine top_unique ((h (n + 1)).symm.le.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨k, hkm, f, x, rfl⟩
    obtain ⟨i, j, g, rfl⟩ := FIOrderedHom.exists_insertAt_comp f (hkm.trans hn)
    exact ⟨Finsupp.single (i, j) (U.map g x), by simp [U.map_comp]⟩
  · induction n with
    | zero =>
      rw [eq_top_iff]; intro y _
      exact Submodule.subset_span ⟨0, Nat.zero_le m, FIOrderedHom.id d 0, y, U.map_id 0 y⟩
    | succ k ih =>
      by_cases hk : k + 1 ≤ m
      · rw [eq_top_iff]; intro y _
        exact Submodule.subset_span ⟨k + 1, hk, FIOrderedHom.id d (k + 1), y, U.map_id (k + 1) y⟩
      · have hkm : m ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hk)
        rw [eq_top_iff]; intro y _; obtain ⟨z, rfl⟩ := h k hkm y
        have hmem : ∀ w : Fin (k + 1) × Fin d →₀ U.obj k,
            stepInsertMap U k w ∈ Submodule.span R
              {y : U.obj (k + 1) | ∃ l ≤ m, ∃ (f : FIOrderedHom d l (k + 1)) (x : U.obj l),
                U.map f x = y} := fun w ↦ by
          induction w using Finsupp.induction_linear with
          | zero => simp
          | add _ _ hz₁ hz₂ => rw [map_add]; exact Submodule.add_mem _ hz₁ hz₂
          | single p x =>
            rw [stepInsertMap_single]
            refine span_map_le_span (U.map (FIOrderedHom.insertAt k p.1 p.2)) ih ?_ x
            rintro _ ⟨l, hlm, f, x₀, rfl⟩
            exact ⟨l, hlm, (FIOrderedHom.insertAt k p.1 p.2).comp f, x₀, U.map_comp _ f x₀⟩
        exact hmem z

/-- Finite generation of an $\mathrm{FI}_{d,o}$-module via a surjection from `freeModOfFB`. -/
@[expose] def IsFinitelyGenerated (U : FIOrderedModule.{u, v} R d) : Prop :=
  ∃ (W : FBModule.{u, v} R) (φ : Hom (freeModOfFB R d W) U),
    W.IsFinitelyGenerated ∧ ∀ n, Function.Surjective (φ.app n)

lemma isGeneratedInDegreeLE_of_freeModOfFB_surj {U : FIOrderedModule.{u, v} R d}
    {W : FBModule.{u, w} R} (φ : Hom (freeModOfFB R d W) U)
    (hsurj : ∀ n, Function.Surjective (φ.app n)) {m : ℕ}
    (hW : W.IsGeneratedInDegreeLE m) : U.IsGeneratedInDegreeLE m := fun n ↦ by
  rw [eq_top_iff]; intro y _; obtain ⟨x, rfl⟩ := hsurj n y
  refine freeModOfFB_induction
    (P := fun a ↦ φ.app n a ∈ Submodule.span R
      {y : U.obj n | ∃ k ≤ m, ∃ (f : FIOrderedHom d k n) (x : U.obj k), U.map f x = y}) W
    (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun k f w ↦ ?_) x
  by_cases hkm : k ≤ m
  · have hnat : φ.app n (freeModOfFB.ofSingle W f w) =
        U.map f.val (φ.app k (freeModOfFB.ofSingle W (monoId d k) w)) := by
      rw [← φ.naturality f.val, freeModOfFB_map_ofSingle, factorMonoRight_comp_monoId, one_smul]
    exact Submodule.subset_span ⟨k, hkm, f.val, _, hnat.symm⟩
  · have hw : w = 0 := hW.eq_zero (Nat.lt_of_not_ge hkm) w
    rw [hw, freeModOfFB.ofSingle_zero, map_zero]; exact Submodule.zero_mem _

/-- Equivalence between finite generation via `freeModOfFB` and degreewise finiteness plus
bounded generation degree. -/
theorem isFinitelyGenerated_iff_finite_and_generatedInDegreeLE (U : FIOrderedModule.{u, v} R d) :
    U.IsFinitelyGenerated ↔ (∀ n, Module.Finite R (U.obj n)) ∧ ∃ m, U.IsGeneratedInDegreeLE m := by
  refine ⟨fun ⟨W, φ, hW, hsurj⟩ ↦ ?_, fun ⟨hfin, m, hm⟩ ↦ ?_⟩
  · obtain ⟨⟨m, hWm⟩, hWfin⟩ := hW
    refine ⟨fun n ↦ ?_, m, isGeneratedInDegreeLE_of_freeModOfFB_surj φ hsurj hWm⟩
    have := freeModOfFB_isFiniteDegree (d := d) W hWfin n
    exact Module.Finite.of_surjective (φ.app n) (hsurj n)
  · let W := U.toFBModule.truncate m
    let φ : Hom (freeModOfFB R d W) U :=
      (freeModOfFBHomEquiv W U).symm (U.toFBModule.truncateIncl m)
    refine ⟨W, φ, U.toFBModule.truncate_isFinitelyGenerated m (fun n _ ↦ hfin n), fun n ↦ ?_⟩
    rw [← LinearMap.range_eq_top]
    refine top_unique ((hm n).symm.le.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨k, hkm, f, x, rfl⟩
    obtain ⟨w, hw⟩ := U.toFBModule.truncateIncl_surjective_of_le m hkm x
    let p := f.factorMonoRight
    refine ⟨freeModOfFB.ofSingle W p.1 (p.2 • w), ?_⟩
    simp only [φ, freeModOfFBHomEquiv_symm_ofSingle, (U.toFBModule.truncateIncl m).map_smul', hw]
    change U.map p.1.val (U.map (FIOrderedHom.ofPerm d p.2) x) = U.map f x
    rw [← U.map_comp, FIOrderedHom.factorMonoRight_comp]

lemma isFinitelyGenerated_of_surjective {U : FIOrderedModule.{u, v} R d}
    {V : FIOrderedModule.{u, w} R d} (π : Hom U V) (hπ : ∀ n, Function.Surjective (π.app n))
    (hU : U.IsFinitelyGenerated) : V.IsFinitelyGenerated := by
  rw [isFinitelyGenerated_iff_finite_and_generatedInDegreeLE] at hU ⊢
  obtain ⟨hfin, m, hm⟩ := hU
  refine ⟨fun n ↦ let _ := hfin n; Module.Finite.of_surjective (π.app n) (hπ n), m, fun n ↦ ?_⟩
  rw [eq_top_iff]; intro y _; obtain ⟨x, rfl⟩ := hπ n y
  refine span_map_le_span (π.app n) (hm n) ?_ x
  rintro _ ⟨k, hkm, f, x₀, rfl⟩
  exact ⟨k, hkm, f, π.app k x₀, (π.naturality f x₀).symm⟩

/-- Finite presentation of an $\mathrm{FI}_{d,o}$-module $U$. -/
@[expose] def IsFinitelyPresented (U : FIOrderedModule.{u, v} R d) : Prop :=
  ∃ (V W : FBModule.{u, v} R) (φ : Hom (freeModOfFB R d W) U)
    (ψ : Hom (freeModOfFB R d V) (freeModOfFB R d W)),
    V.IsFinitelyGenerated ∧ W.IsFinitelyGenerated ∧
    (∀ n, Function.Surjective (φ.app n)) ∧
    ∀ n, LinearMap.range (ψ.app n) = LinearMap.ker (φ.app n)

/-- Finite presentation of an $\mathrm{FI}_{d,o}$-module $U$ in degree $\le N$: both the
generating and relation $\mathrm{FB}$-modules are finitely generated and generated in
degree $\le N$. -/
@[expose] def IsPresentedInDegreeLE (U : FIOrderedModule.{u, v} R d) (N : ℕ) : Prop :=
  ∃ (V W : FBModule.{u, v} R) (φ : Hom (freeModOfFB R d W) U)
    (ψ : Hom (freeModOfFB R d V) (freeModOfFB R d W)),
    V.IsFinitelyGenerated ∧ W.IsFinitelyGenerated ∧
    V.IsGeneratedInDegreeLE N ∧ W.IsGeneratedInDegreeLE N ∧
    (∀ n, Function.Surjective (φ.app n)) ∧
    ∀ n, LinearMap.range (ψ.app n) = LinearMap.ker (φ.app n)

lemma isFinitelyPresented_iff_exists_isPresentedInDegreeLE (U : FIOrderedModule.{u, v} R d) :
    U.IsFinitelyPresented ↔ ∃ N, U.IsPresentedInDegreeLE N := by
  refine ⟨fun ⟨V, W, φ, ψ, hV, hW, hsurj, hexact⟩ ↦ ?_,
    fun ⟨_, V, W, φ, ψ, hV, hW, _, _, hsurj, hexact⟩ ↦ ⟨V, W, φ, ψ, hV, hW, hsurj, hexact⟩⟩
  rcases hV with ⟨⟨N₁, hN₁⟩, hfV⟩; rcases hW with ⟨⟨N₂, hN₂⟩, hfW⟩
  exact ⟨max N₁ N₂, V, W, φ, ψ, ⟨⟨N₁, hN₁⟩, hfV⟩, ⟨⟨N₂, hN₂⟩, hfW⟩,
    hN₁.mono (le_max_left _ _), hN₂.mono (le_max_right _ _), hsurj, hexact⟩

private lemma exists_surj_freeOnFinset (W : FBModule.{u, v} R) (hW : W.IsFinitelyGenerated) :
    ∃ (S : Finset (Σ n, W.obj n)) (π : FBModule.Hom (FBModule.freeOnFinset (R := R) S) W),
      ∀ n, Function.Surjective (π.app n) := by
  classical
  obtain ⟨⟨N, hWN⟩, hWfin⟩ := hW
  choose G hG using fun n : ℕ ↦ (hWfin n).fg_top
  let S : Finset (Σ n, W.obj n) :=
    (Finset.range (N + 1)).biUnion fun n ↦ (G n).image fun w ↦ ⟨n, w⟩
  refine ⟨S, FBModule.freeOnFinset.lift S W fun p ↦ p.val.2, fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · rw [← LinearMap.range_eq_top]
    refine top_unique ((hG n).symm.le.trans (Submodule.span_le.mpr fun w hw ↦ ?_))
    have hmem : (⟨n, w⟩ : Σ k, W.obj k) ∈ S :=
      Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn),
        Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩
    exact ⟨FBModule.freeOnFinset.basisElem S ⟨⟨n, w⟩, hmem⟩,
      FBModule.freeOnFinset_lift_basisElem S W (fun p ↦ p.val.2) ⟨⟨n, w⟩, hmem⟩⟩
  · intro w; exact ⟨0, by rw [map_zero]; exact (hWN.eq_zero (Nat.lt_of_not_ge hn) w).symm⟩

private lemma exists_lift_freeOnFinset {α : ℕ → Type v} (S : Finset (Σ n, α n))
    {A : FIOrderedModule.{u, w} R d} {B : FIOrderedModule.{u, z} R d}
    (π : Hom A B) (hπ : ∀ n, Function.Surjective (π.app n))
    (φ : Hom (freeModOfFB R d (FBModule.freeOnFinset (R := R) S)) B) :
    ∃ ψ : Hom (freeModOfFB R d (FBModule.freeOnFinset (R := R) S)) A, π.comp ψ = φ := by
  let F := FBModule.freeOnFinset (R := R) S
  let gB : ∀ p : S, B.obj p.val.1 := fun p ↦
    (freeModOfFBHomEquiv F B φ).app p.val.1 (FBModule.freeOnFinset.basisElem S p)
  choose gA hgA using fun p : S ↦ hπ p.val.1 (gB p)
  let ψFB := FBModule.freeOnFinset.lift S A.toFBModule gA
  refine ⟨(freeModOfFBHomEquiv F A).symm ψFB, (freeModOfFBHomEquiv F B).injective ?_⟩
  ext k (f : F.obj k)
  have hlhs : ((freeModOfFBHomEquiv F B) (π.comp ((freeModOfFBHomEquiv F A).symm ψFB))).app k f =
      π.app k (ψFB.app k f) := by
    change π.app k (((freeModOfFBHomEquiv F A).symm ψFB).app k
      (freeModOfFB.ofSingle F (monoId d k) f)) = π.app k (ψFB.app k f)
    rw [freeModOfFBHomEquiv_symm_ofSingle]
    exact congrArg (π.app k) (A.map_id k (ψFB.app k f))
  rw [hlhs]
  have hf : f = ∑ q : { p : S // p.val.1 = k },
      (f q).sum fun τ r ↦ r • (τ •
          (q.property ▸ FBModule.freeOnFinset.basisElem S q.val : F.obj k)) := by
    classical
    let evalQ (q₀ : { p : S // p.val.1 = k }) : F.obj k →+ (Equiv.Perm (Fin k) →₀ R) :=
      { toFun := fun g ↦ g q₀, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    funext q₀
    change evalQ q₀ f = evalQ q₀ (∑ q : { p : S // p.val.1 = k },
      (f q).sum fun τ r ↦ r • (τ •
          (q.property ▸ FBModule.freeOnFinset.basisElem S q.val : F.obj k)))
    rw [map_sum, Finset.sum_eq_single q₀]
    · simp only [Finsupp.sum, map_sum]
      have hbase : (q₀.property ▸ FBModule.freeOnFinset.basisElem S q₀.val : F.obj k) q₀ =
          Finsupp.single 1 1 := by
        rcases q₀ with ⟨p, rfl⟩; exact FBModule.freeOnFinset_basisElem_self S p
      have hterm : ∀ τ : Equiv.Perm (Fin k),
          evalQ q₀ (f q₀ τ • (τ •
              (q₀.property ▸ FBModule.freeOnFinset.basisElem S q₀.val : F.obj k))) =
            Finsupp.single τ (f q₀ τ) := fun τ ↦ by
        change f q₀ τ • ((q₀.property ▸ FBModule.freeOnFinset.basisElem S q₀.val : F.obj k)
            q₀).mapDomain
            (fun ρ ↦ τ * ρ) = Finsupp.single τ (f q₀ τ)
        rw [hbase, Finsupp.mapDomain_single, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp_rw [hterm]; exact (Finsupp.sum_single (f q₀)).symm
    · intro q _ hne
      simp only [Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      have hzero : (q.property ▸ FBModule.freeOnFinset.basisElem S q.val : F.obj k) q₀ = 0 := by
        rcases q with ⟨p, rfl⟩
        exact FBModule.freeOnFinset_basisElem_ne S p q₀ (fun h ↦ hne (Subtype.ext h.symm))
      change f q τ • ((q.property ▸ FBModule.freeOnFinset.basisElem S q.val : F.obj k) q₀).mapDomain
          (fun ρ ↦ τ * ρ) = 0
      rw [hzero, Finsupp.mapDomain_zero, smul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hphi : (freeModOfFBHomEquiv F B φ).app k f =
      ∑ q : { p : S // p.val.1 = k }, (f q).sum fun τ r ↦ r • (τ • (q.property ▸ gB q.val)) := by
    conv_lhs => rw [hf]
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Finsupp.sum, map_sum, map_smul]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [(freeModOfFBHomEquiv F B φ).map_smul']
    congr 2; rcases q with ⟨p, rfl⟩; rfl
  rw [hphi]
  change π.app k (∑ q : { p : S // p.val.1 =
      k }, (f q).sum fun τ r ↦ r • (τ • (q.property ▸ gA q.val))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Finsupp.sum, map_sum, map_smul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  change (f q) τ • π.app k (A.map (FIOrderedHom.ofPerm d τ) (q.property ▸ gA q.val)) =
    (f q) τ • B.map (FIOrderedHom.ofPerm d τ) (q.property ▸ gB q.val)
  rw [π.naturality]
  congr 2; rcases q with ⟨p, rfl⟩; exact hgA p

/-- Functoriality of `freeModOfFB R d` on morphisms of $\mathrm{FB}$-modules. -/
@[expose] noncomputable def freeModOfFB.mapHom {V : FBModule.{u, v} R} {W : FBModule.{u, w} R}
    (f : FBModule.Hom V W) : Hom (freeModOfFB R d V) (freeModOfFB R d W) :=
  (freeModOfFBHomEquiv V (freeModOfFB R d W)).symm
    { app := fun n ↦ ((freeModOfFB.unit R d W).app n).comp (f.app n)
      map_smul' := fun n σ v ↦ by
        simp only [LinearMap.comp_apply, f.map_smul', (freeModOfFB.unit R d W).map_smul'] }

lemma freeModOfFB_mapHom_ofSingle {V : FBModule.{u, v} R} {W : FBModule.{u, w} R}
    (f : FBModule.Hom V W) {n m : ℕ} (e : FIOrderedHom.MonoFIOrderedHom d n m) (v : V.obj n) :
    (freeModOfFB.mapHom (d := d) f).app m (freeModOfFB.ofSingle V e v) =
      freeModOfFB.ofSingle W e (f.app n v) := by
  rw [freeModOfFB.mapHom, freeModOfFBHomEquiv_symm_ofSingle]
  simp only [LinearMap.comp_apply]
  change (freeModOfFB R d W).map e.val (freeModOfFB.ofSingle W (monoId d n) (f.app n v)) = _
  rw [freeModOfFB_map_ofSingle, factorMonoRight_comp_monoId, one_smul]

lemma freeModOfFB_mapHom_surjective {V : FBModule.{u, v} R} {W : FBModule.{u, w} R}
    (f : FBModule.Hom V W) (hf : ∀ n, Function.Surjective (f.app n)) (m : ℕ) :
    Function.Surjective ((freeModOfFB.mapHom (d := d) f).app m) := fun x ↦
  freeModOfFB_induction (P := fun y ↦ ∃ a, (freeModOfFB.mapHom (d := d) f).app m a = y) W
    ⟨0, map_zero _⟩ (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [map_add, ha, hb]⟩)
    (fun n e w ↦ let ⟨v, hv⟩ := hf n w
      ⟨freeModOfFB.ofSingle V e v, by rw [freeModOfFB_mapHom_ofSingle, hv]⟩) x

private lemma freeModOfFB_mapHom_eq {V : FBModule.{u, v} R} {W : FBModule.{u, w} R}
    (f : FBModule.Hom V W) (m : ℕ) (x : FreeModOfFBObj R d V m) :
    ((freeModOfFB.mapHom (d := d) f).app m x : FreeModOfFBObj R d W m) =
      DirectSum.map (fun k ↦ (Finsupp.mapRange.linearMap (f.app k)).toAddMonoidHom) x := by
  let L : FreeModOfFBObj R d V m →+ FreeModOfFBObj R d W m :=
    ((freeModOfFB.mapHom (d := d) f).app m).toAddMonoidHom
  let R' : FreeModOfFBObj R d V m →+ FreeModOfFBObj R d W m :=
    DirectSum.map fun k ↦ (Finsupp.mapRange.linearMap (f.app k)).toAddMonoidHom
  change L x = R' x
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | of k g =>
    induction g using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | single e v =>
      change (freeModOfFB.mapHom (d := d) f).app m (freeModOfFB.ofSingle V e v) =
        DirectSum.map (fun r ↦ (Finsupp.mapRange.linearMap (f.app r)).toAddMonoidHom)
          (DirectSum.of (fun r ↦ FIOrderedHom.MonoFIOrderedHom d r m →₀ V.obj r) k
            (Finsupp.single e v))
      rw [freeModOfFB_mapHom_ofSingle, DirectSum.map_of, freeModOfFB.ofSingle_def]
      congr 1
      exact (Finsupp.mapRange_single (f := f.app k) (hf := map_zero _)).symm

private lemma ker_freeModOfFB_mapHom_isFinitelyGenerated [IsNoetherianRing R]
    {V : FBModule.{u, v} R} {W : FBModule.{u, w} R} (hV : V.IsFinitelyGenerated)
    (f : FBModule.Hom V W) :
    (freeModOfFB.mapHom (d := d) f).ker.toFIOrderedModule.IsFinitelyGenerated := by
  classical
  obtain ⟨⟨N, hVN⟩, hVfin⟩ := hV
  let actK (k : ℕ) : DistribMulAction (Equiv.Perm (Fin k)) (LinearMap.ker (f.app k)) :=
    { smul := fun σ x ↦ ⟨σ • x.val, by
        rw [LinearMap.mem_ker, f.map_smul', LinearMap.mem_ker.mp x.property, smul_zero]⟩
      one_smul := fun x ↦ Subtype.ext (one_smul _ x.val)
      mul_smul := fun σ τ x ↦ Subtype.ext (mul_smul σ τ x.val)
      smul_zero := fun σ ↦ Subtype.ext (smul_zero σ)
      smul_add := fun σ x y ↦ Subtype.ext (smul_add σ x.val y.val) }
  let K : FBModule.{u, v} R :=
    { obj := fun k ↦ LinearMap.ker (f.app k)
      instDistribMulAction := actK
      instSMulCommClass := fun k ↦ let _ := actK k
        { smul_comm := fun σ r x ↦ Subtype.ext (smul_comm σ r x.val) } }
  have hKfg : K.IsFinitelyGenerated :=
    ⟨⟨N, fun k hk ↦ ⟨fun a b ↦ Subtype.ext ((hVN.eq_zero hk a.val).trans
        (hVN.eq_zero hk b.val).symm)⟩⟩,
      fun k ↦ let _ := hVfin k; inferInstance⟩
  let ιK : FBModule.Hom K V :=
    { app := fun k ↦ (LinearMap.ker (f.app k)).subtype, map_smul' := fun _ _ _ ↦ rfl }
  let gK : Hom (freeModOfFB R d K) (freeModOfFB.mapHom (d := d) f).ker.toFIOrderedModule :=
    { app := fun m ↦ ((freeModOfFB.mapHom (d := d) ιK).app m).codRestrict _ fun x ↦ by
        refine freeModOfFB_induction (P := fun y ↦ (freeModOfFB.mapHom (d := d) f).app m
          ((freeModOfFB.mapHom (d := d) ιK).app m y) = 0) K (by simp)
          (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂, add_zero]) (fun k e v ↦ ?_) x
        rw [freeModOfFB_mapHom_ofSingle, freeModOfFB_mapHom_ofSingle]
        have hv0 : f.app k (ιK.app k v) = 0 := v.property
        rw [hv0, freeModOfFB.ofSingle_zero]
      naturality := fun h x ↦ Subtype.ext ((freeModOfFB.mapHom (d := d) ιK).naturality h x) }
  refine isFinitelyGenerated_of_surjective gK (fun m ⟨x, hx⟩ ↦ ?_)
    ⟨K, Hom.id _, hKfg, fun _ ↦ Function.surjective_id⟩
  let xD : FreeModOfFBObj R d V m := x
  have hcoeff : ∀ k (e : FIOrderedHom.MonoFIOrderedHom d k m), xD k e ∈ LinearMap.ker (f.app k) :=
    fun k e ↦ by
      rw [LinearMap.mem_ker]
      have hmap : DirectSum.map (fun r ↦ (Finsupp.mapRange.linearMap (f.app r)).toAddMonoidHom) xD =
          0 := by rw [← freeModOfFB_mapHom_eq f m xD]; exact hx
      have hk0 : (DirectSum.map
          (fun r ↦ (Finsupp.mapRange.linearMap (f.app r)).toAddMonoidHom) xD k) e = 0 := by
        rw [hmap]; rfl
      simpa [Finsupp.mapRange.linearMap_apply] using hk0
  let mkEntry (k : ℕ) : FIOrderedHom.MonoFIOrderedHom d k m →₀ K.obj k :=
    { support := (xD k).support
      toFun := fun e ↦ ⟨xD k e, hcoeff k e⟩
      mem_support_toFun := fun e ↦ by
        simp only [Finsupp.mem_support_iff, ne_eq]
        exact not_congr ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩ }
  let mkK : FreeModOfFBObj R d K m :=
    ∑ k ∈ xD.support, DirectSum.of (fun r ↦ FIOrderedHom.MonoFIOrderedHom d r m →₀ K.obj r)
      k (mkEntry k)
  refine ⟨mkK, Subtype.ext ?_⟩
  change ((freeModOfFB.mapHom (d := d) ιK).app m mkK : FreeModOfFBObj R d V m) = xD
  rw [freeModOfFB_mapHom_eq ιK m mkK]
  have hmap : DirectSum.map (fun r ↦ (Finsupp.mapRange.linearMap (ιK.app r)).toAddMonoidHom) mkK =
      ∑ k ∈ xD.support, DirectSum.of (fun r ↦ FIOrderedHom.MonoFIOrderedHom d r m →₀ V.obj r)
        k (xD k) := by
    dsimp only [mkK]; rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [DirectSum.map_of]
    congr 1; ext e; rfl
  rw [hmap]
  exact DirectSum.sum_support_of xD

/-- Extension lemma for finite generation along a degreewise short exact sequence. -/
lemma isFinitelyGenerated_of_shortExact {A : FIOrderedModule.{u, v} R d}
    {B : FIOrderedModule.{u, w} R d} {C : FIOrderedModule.{u, z} R d}
    (ι : Hom A B) (π : Hom B C)
    (hsurj : ∀ n, Function.Surjective (π.app n))
    (hexact : ∀ n, LinearMap.range (ι.app n) = LinearMap.ker (π.app n))
    (hA : A.IsFinitelyGenerated) (hC : C.IsFinitelyGenerated) : B.IsFinitelyGenerated := by
  rw [isFinitelyGenerated_iff_finite_and_generatedInDegreeLE] at hA hC ⊢
  obtain ⟨hAfin, mA, hmA⟩ := hA; obtain ⟨hCfin, mC, hmC⟩ := hC
  refine ⟨fun n ↦ ?_, max mA mC, fun n ↦ ?_⟩
  · have := hAfin n; have := hCfin n
    have : Module.Finite R (LinearMap.ker (π.app n)) := by
      rw [← hexact n]; exact Module.Finite.range (ι.app n)
    have : Module.Finite R (B.obj n ⧸ LinearMap.ker (π.app n)) :=
      Module.Finite.of_surjective ((π.app n).quotKerEquivOfSurjective (hsurj n)).symm.toLinearMap
        ((π.app n).quotKerEquivOfSurjective (hsurj n)).symm.surjective
    exact Module.Finite.of_submodule_quotient (LinearMap.ker (π.app n))
  · rw [eq_top_iff]; intro b _
    let S : Set (B.obj n) :=
      {y | ∃ k ≤ max mA mC, ∃ (f : FIOrderedHom d k n) (x : B.obj k), B.map f x = y}
    have hπb : π.app n b ∈ Submodule.span R
        {y : C.obj n | ∃ k ≤ mC, ∃ (f : FIOrderedHom d k n) (x : C.obj k), C.map f x = y} := by
      rw [hmC n]; trivial
    have hex : ∃ b' ∈ Submodule.span R S, π.app n b' = π.app n b := by
      refine Submodule.span_induction
        (p := fun c _ ↦ ∃ b' ∈ Submodule.span R S, π.app n b' = c)
        ?_ ⟨0, Submodule.zero_mem _, map_zero _⟩
        (fun _ _ _ _ ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩ ↦
          ⟨b₁ + b₂, Submodule.add_mem _ hb₁ hb₂, by rw [map_add, h₁, h₂]⟩)
        (fun r _ _ ⟨b₁, hb₁, h₁⟩ ↦
          ⟨r • b₁, Submodule.smul_mem _ r hb₁, by rw [map_smul, h₁]⟩) hπb
      rintro _ ⟨k, hkm, f, c₀, rfl⟩
      obtain ⟨b₀, rfl⟩ := hsurj k c₀
      exact ⟨B.map f b₀, Submodule.subset_span ⟨k, hkm.trans (le_max_right _ _), f, b₀, rfl⟩,
        π.naturality f b₀⟩
    obtain ⟨b', hb'S, hπeq⟩ := hex
    have hker : b - b' ∈ LinearMap.ker (π.app n) := by
      rw [LinearMap.mem_ker, map_sub, hπeq, sub_self]
    rw [← hexact n] at hker; obtain ⟨a, ha⟩ := hker
    have ha_span : b - b' ∈ Submodule.span R S := by
      rw [← ha]; refine span_map_le_span (ι.app n) (hmA n) ?_ a
      rintro _ ⟨k, hkm, f, a₀, rfl⟩
      exact ⟨k, hkm.trans (le_max_left _ _), f, ι.app k a₀, (ι.naturality f a₀).symm⟩
    have : b = (b - b') + b' := by abel
    rw [this]; exact Submodule.add_mem _ ha_span hb'S

/-- **Schanuel / Presentation Independence**: over a Noetherian commutative ring $R$, if $U$ is a
finitely presented $\mathrm{FI}_{d,o}$-module, then for any finitely generated $\mathrm{FB}$-module
$W'$ and any degreewise surjective morphism
$\varphi' : M^{\mathrm{FI}_{d,o}}(W') \twoheadrightarrow U$, the kernel $\ker \varphi'$ is a
finitely generated $\mathrm{FI}_{d,o}$-module. -/
theorem ker_isFinitelyGenerated_of_isFinitelyPresented [IsNoetherianRing R]
    {U : FIOrderedModule.{u, v} R d} (hU : U.IsFinitelyPresented)
    {W' : FBModule.{u, w} R} (hW' : W'.IsFinitelyGenerated)
    (φ' : Hom (freeModOfFB R d W') U) (hφ' : ∀ n, Function.Surjective (φ'.app n)) :
    φ'.ker.toFIOrderedModule.IsFinitelyGenerated := by
  obtain ⟨V, W, φ, ψ, hV, hW, hφ, hexact⟩ := hU
  obtain ⟨S, πW, hπW⟩ := exists_surj_freeOnFinset W hW
  let FW := freeModOfFB R d (FBModule.freeOnFinset (R := R) S)
  let pW : Hom FW (freeModOfFB R d W) := freeModOfFB.mapHom πW
  have hpW : ∀ n, Function.Surjective (pW.app n) := freeModOfFB_mapHom_surjective πW hπW
  let φ₁ : Hom FW U := φ.comp pW
  have hkerφ_fg : φ.ker.toFIOrderedModule.IsFinitelyGenerated := by
    let ψ' : Hom (freeModOfFB R d V) φ.ker.toFIOrderedModule :=
      { app := fun n ↦ (ψ.app n).codRestrict (φ.ker.carrier n) fun x ↦ by
          rw [Hom.ker_carrier, ← hexact n]; exact ⟨x, rfl⟩
        naturality := fun g x ↦ Subtype.ext (ψ.naturality g x) }
    refine isFinitelyGenerated_of_surjective ψ' (fun n ⟨y, hy⟩ ↦ ?_)
      ⟨V, Hom.id _, hV, fun _ ↦ Function.surjective_id⟩
    rw [Hom.ker_carrier, ← hexact n] at hy; obtain ⟨x, rfl⟩ := hy; exact ⟨x, Subtype.ext rfl⟩
  have hkerpW_fg : pW.ker.toFIOrderedModule.IsFinitelyGenerated :=
    ker_freeModOfFB_mapHom_isFinitelyGenerated (FBModule.freeOnFinset_isFinitelyGenerated S) πW
  have hkerφ₁_fg : φ₁.ker.toFIOrderedModule.IsFinitelyGenerated := by
    let ι₁ : Hom pW.ker.toFIOrderedModule φ₁.ker.toFIOrderedModule :=
      { app := fun n ↦ (pW.ker.carrier n).subtype.codRestrict (φ₁.ker.carrier n) fun x ↦ by
          change φ.app n (pW.app n x.val) = 0; rw [x.property, map_zero]
        naturality := fun _ _ ↦ rfl }
    let π₁ : Hom φ₁.ker.toFIOrderedModule φ.ker.toFIOrderedModule :=
      { app := fun n ↦ ((pW.app n).comp (φ₁.ker.carrier n).subtype).codRestrict
          (φ.ker.carrier n) fun x ↦ x.property
        naturality := fun f x ↦ Subtype.ext (pW.naturality f x.val) }
    refine isFinitelyGenerated_of_shortExact ι₁ π₁ (fun n ⟨y, hy⟩ ↦ ?_) (fun n ↦ ?_)
      hkerpW_fg hkerφ_fg
    · obtain ⟨x, rfl⟩ := hpW n y; exact ⟨⟨x, hy⟩, Subtype.ext rfl⟩
    · ext x
      refine ⟨fun ⟨a, heq⟩ ↦ ?_, fun hpx ↦ ?_⟩
      · change π₁.app n x = 0; apply Subtype.ext
        change pW.app n x.val = 0
        have hax : a.val = x.val := congrArg Subtype.val heq
        rw [← hax]; exact a.property
      · have hpx' : pW.app n x.val = 0 := congrArg Subtype.val hpx
        exact ⟨⟨x.val, hpx'⟩, Subtype.ext rfl⟩
  obtain ⟨f, hf⟩ := exists_lift_freeOnFinset S φ' hφ' φ₁
  let fK : Hom φ₁.ker.toFIOrderedModule φ'.ker.toFIOrderedModule :=
    { app := fun n ↦ ((f.app n).comp (φ₁.ker.carrier n).subtype).codRestrict
        (φ'.ker.carrier n) fun x ↦ by
          change φ'.app n (f.app n x.val) = 0
          have := congrArg (fun h ↦ h.app n x.val) hf
          simpa using this.trans x.property
      naturality := fun g x ↦ Subtype.ext (f.naturality g x.val) }
  have hcoker_fg : f.range.quotient.IsFinitelyGenerated :=
    isFinitelyGenerated_of_surjective f.range.quotientMkHom
      (fun _ ↦ Submodule.Quotient.mk_surjective _)
      ⟨W', Hom.id _, hW', fun _ ↦ Function.surjective_id⟩
  let qK : Hom φ'.ker.toFIOrderedModule f.range.quotient :=
    f.range.quotientMkHom.comp φ'.ker.inclusionHom
  refine isFinitelyGenerated_of_shortExact fK qK (fun n y ↦ ?_) (fun n ↦ ?_)
    hkerφ₁_fg hcoker_fg
  · obtain ⟨w', rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨w, hw⟩ := hφ n (φ'.app n w'); obtain ⟨a, rfl⟩ := hpW n w
    have hmem : w' - f.app n a ∈ φ'.ker.carrier n := by
      rw [Hom.ker_carrier, LinearMap.mem_ker, map_sub]
      have hfa : φ'.app n (f.app n a) = φ₁.app n a := congrArg (fun h ↦ h.app n a) hf
      rw [hfa]; change φ'.app n w' - φ.app n (pW.app n a) = 0; rw [hw, sub_self]
    refine ⟨⟨w' - f.app n a, hmem⟩, ?_⟩
    change Submodule.Quotient.mk (w' - f.app n a) = Submodule.Quotient.mk w'
    rw [Submodule.Quotient.eq]
    have : w' - f.app n a - w' = -(f.app n a) := by abel
    rw [this]; exact Submodule.neg_mem _ ⟨a, rfl⟩
  · ext x
    refine ⟨fun ⟨a, heq⟩ ↦ ?_, fun hq ↦ ?_⟩
    · change Submodule.Quotient.mk x.val = (0 : (freeModOfFB R d W').obj n ⧸ f.range.carrier n)
      rw [Submodule.Quotient.mk_eq_zero]; exact ⟨a.val, congrArg Subtype.val heq⟩
    · have hq' : Submodule.Quotient.mk x.val =
          (0 : (freeModOfFB R d W').obj n ⧸ f.range.carrier n) := hq
      rw [Submodule.Quotient.mk_eq_zero] at hq'
      obtain ⟨a, ha⟩ := hq'
      have ha_ker : a ∈ φ₁.ker.carrier n := by
        rw [Hom.ker_carrier, LinearMap.mem_ker]
        have hfa : φ'.app n (f.app n a) = φ₁.app n a := congrArg (fun h ↦ h.app n a) hf
        rw [← hfa, ha]; exact x.property
      exact ⟨⟨a, ha_ker⟩, Subtype.ext ha⟩

/-- Monotonicity of `IsPresentedInDegreeLE` in the degree bound. -/
theorem IsPresentedInDegreeLE.mono {U : FIOrderedModule.{u, v} R d} {N₁ N₂ : ℕ}
    (h : U.IsPresentedInDegreeLE N₁) (hle : N₁ ≤ N₂) : U.IsPresentedInDegreeLE N₂ := by
  rcases h with ⟨V, W, φ, ψ, hV, hW, hVN, hWN, hsurj, hexact⟩
  exact ⟨V, W, φ, ψ, hV, hW, hVN.mono hle, hWN.mono hle, hsurj, hexact⟩

/-- Over a Noetherian commutative ring `R`, if `U` is a finitely presented `FI_{d,o}`-module, then
every finitely generated `FB`-module `W'` equipped with a degreewise surjective presentation
`φ' : freeModOfFB R d W' ↠ U` admits a finitely generated relation `FB`-module `V'` and an exact
presentation `freeModOfFB R d V' → freeModOfFB R d W' → U → 0`. -/
theorem exists_finitePresentation_of_isFinitelyPresented [IsNoetherianRing R]
    {U : FIOrderedModule.{u, v} R d} (hU : U.IsFinitelyPresented)
    {W' : FBModule.{u, v} R} (hW' : W'.IsFinitelyGenerated)
    (φ' : Hom (freeModOfFB R d W') U) (hφ' : ∀ n, Function.Surjective (φ'.app n)) :
    ∃ (V' : FBModule.{u, v} R) (ψ' : Hom (freeModOfFB R d V') (freeModOfFB R d W')),
      V'.IsFinitelyGenerated ∧ ∀ n, LinearMap.range (ψ'.app n) = LinearMap.ker (φ'.app n) := by
  obtain ⟨V', ψK, hV', hψK⟩ := ker_isFinitelyGenerated_of_isFinitelyPresented hU hW' φ' hφ'
  refine ⟨V', φ'.ker.inclusionHom.comp ψK, hV', fun n ↦ ?_⟩
  ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker, Hom.comp_app]
  exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ (ψK.app n v).property,
    fun hx ↦ let ⟨v, hv⟩ := hψK n ⟨x, hx⟩; ⟨v, congrArg Subtype.val hv⟩⟩

end Presentation

/-! ### Two-Step Exactness on Free Modules and the Snake-Lemma Bridge -/

section TwoStep
variable {R : Type u} [CommRing R] {d : ℕ}

/-- Index type for two-step commutativity relations at degree $n + 1$. -/
abbrev TwoStepIdx (d n : ℕ) : Type :=
  { p : (Fin (n + 2) × Fin (n + 2)) × (Fin d × Fin d) // p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2 }

/-- The two-step relation map
$\bigoplus_{i_1 \ne i_2,\, j_1 \ne j_2} U_n \to \bigoplus_{(i, j)} U_{n+1}$. -/
@[expose] noncomputable def twoStepRelMap (U : FIOrderedModule.{u, v} R d) (n : ℕ) :
    (TwoStepIdx d n →₀ U.obj n) →ₗ[R] (Fin (n + 2) × Fin d →₀ U.obj (n + 1)) :=
  Finsupp.lsum R fun idx : TwoStepIdx d n ↦
    (Finsupp.lsingle (idx.val.1.2, idx.val.2.2)).comp
      (U.map (FIOrderedHom.insertAt n (FIOrderedHom.succAbovePre idx.property.1) idx.val.2.1)) -
    (Finsupp.lsingle (idx.val.1.1, idx.val.2.1)).comp
      (U.map (FIOrderedHom.insertAt n (FIOrderedHom.succAbovePre idx.property.1.symm) idx.val.2.2))

@[simp, grind =] lemma twoStepRelMap_single (U : FIOrderedModule.{u, v} R d) (n : ℕ)
    (idx : TwoStepIdx d n) (x : U.obj n) :
    twoStepRelMap U n (Finsupp.single idx x) =
      Finsupp.single (idx.val.1.2, idx.val.2.2)
          (U.map (FIOrderedHom.insertAt n
              (FIOrderedHom.succAbovePre idx.property.1) idx.val.2.1) x) -
      Finsupp.single (idx.val.1.1, idx.val.2.1)
          (U.map (FIOrderedHom.insertAt n (FIOrderedHom.succAbovePre idx.property.1.symm)
            idx.val.2.2) x) := by
  simp [twoStepRelMap]

/-- The two-step relations always lie in the kernel of `stepInsertMap U (n + 1)`. -/
theorem stepInsertMap_comp_twoStepRelMap (U : FIOrderedModule.{u, v} R d) (n : ℕ) :
    (stepInsertMap U (n + 1)).comp (twoStepRelMap U n) = 0 := by
  ext idx x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
    twoStepRelMap_single, map_sub, stepInsertMap_single, ← U.map_comp]
  rw [FIOrderedHom.insertAt_comp_insertAt_comm idx.property.1 idx.property.2, sub_self]

/-- Functoriality of the domain of `stepInsertMap`. -/
@[expose] noncomputable def stepDomMap {U : FIOrderedModule.{u, v} R d}
    {V : FIOrderedModule.{u, w} R d} (φ : Hom U V) (n : ℕ) :
    (Fin (n + 1) × Fin d →₀ U.obj n) →ₗ[R] (Fin (n + 1) × Fin d →₀ V.obj n) :=
  Finsupp.mapRange.linearMap (φ.app n)

lemma stepInsertMap_naturality {U : FIOrderedModule.{u, v} R d} {V : FIOrderedModule.{u, w} R d}
    (φ : Hom U V) (n : ℕ) (z : Fin (n + 1) × Fin d →₀ U.obj n) :
    φ.app (n + 1) (stepInsertMap U n z) = stepInsertMap V n (stepDomMap φ n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | single p x =>
    change φ.app (n + 1) (stepInsertMap U n (Finsupp.single (p.1, p.2) x)) =
      stepInsertMap V n (Finsupp.mapRange (φ.app n) (map_zero _) (Finsupp.single (p.1, p.2) x))
    rw [Finsupp.mapRange_single, stepInsertMap_single, stepInsertMap_single, φ.naturality]

lemma twoStepRelMap_naturality {U : FIOrderedModule.{u, v} R d} {V : FIOrderedModule.{u, w} R d}
    (φ : Hom U V) (n : ℕ) (z : TwoStepIdx d n →₀ U.obj n) :
    stepDomMap φ (n + 1) (twoStepRelMap U n z) =
      twoStepRelMap V n (Finsupp.mapRange.linearMap (φ.app n) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | single idx x =>
    simp only [stepDomMap, twoStepRelMap_single, map_sub, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single, φ.naturality]

/-- On `freeModOfFB R d W`, `stepInsertMap` at step `n` is surjective when `W.obj (n + 1)` is
subsingleton. -/
theorem surjective_stepInsertMap_freeModOfFB (W : FBModule.{u, v} R) (n : ℕ)
    (hW : Subsingleton (W.obj (n + 1))) :
    Function.Surjective (stepInsertMap (freeModOfFB R d W) n) := fun x ↦ by
  refine freeModOfFB_induction (P := fun y ↦ ∃ z, stepInsertMap (freeModOfFB R d W) n z = y) W
    ⟨0, map_zero _⟩ (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [map_add, ha, hb]⟩)
    (fun k f w ↦ ?_) x
  by_cases hk : k = n + 1
  · subst hk
    have hw : w = 0 := Subsingleton.elim w 0
    refine ⟨0, ?_⟩; rw [hw, map_zero, freeModOfFB.ofSingle_zero]
  · have hkn : k ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne f.val.le_of_hom hk)
    obtain ⟨i, j, g₀, hg₀⟩ := FIOrderedHom.exists_insertAt_comp f.val hkn
    have hmono_g₀ : StrictMono g₀.emb := fun a b hab ↦ by
      have hlt := f.property hab; rw [hg₀] at hlt
      simpa [FIOrderedHom.comp_emb, FIOrderedHom.insertAt_emb] using
        (Fin.succAbove_lt_succAbove_iff (p := i)).mp hlt
    let g : FIOrderedHom.MonoFIOrderedHom d k n := ⟨g₀, hmono_g₀⟩
    refine ⟨Finsupp.single (i, j) (freeModOfFB.ofSingle W g w), ?_⟩
    rw [stepInsertMap_single, freeModOfFB_map_ofSingle]
    have hfac : ((FIOrderedHom.insertAt n i j).comp g.val).factorMonoRight = (f, 1) := by
      have : (FIOrderedHom.insertAt n i j).comp g.val = f.val.comp (FIOrderedHom.ofPerm d 1) := by
        rw [← hg₀, FIOrderedHom.ofPerm_one, FIOrderedHom.comp_id]
      rw [this]; exact FIOrderedHom.factorMonoRight_comp_ofPerm f 1
    rw [hfac, one_smul]

private lemma strictMono_insertAt_comp {k m : ℕ} (i : Fin (m + 1)) (j : Fin d)
    (g : FIOrderedHom.MonoFIOrderedHom d k m) :
    StrictMono ((FIOrderedHom.insertAt m i j).comp g.val).emb := fun _ _ hab ↦ by
  simpa [FIOrderedHom.comp_emb, FIOrderedHom.insertAt_emb] using
    (Fin.succAbove_lt_succAbove_iff (p := i)).mpr (g.property hab)

/-- **Two-step exactness on free $\mathrm{FI}_{d,o}$-modules**: for every $\mathrm{FB}$-module $W$
and every $n \in \mathbb{N}$, `ker (stepInsertMap (freeModOfFB R d W) (n + 1))` equals
`range (twoStepRelMap (freeModOfFB R d W) n)`. -/
theorem ker_stepInsertMap_freeModOfFB_eq_range_twoStepRelMap (W : FBModule.{u, v} R) (n : ℕ) :
    LinearMap.ker (stepInsertMap (freeModOfFB R d W) (n + 1)) =
      LinearMap.range (twoStepRelMap (freeModOfFB R d W) n) := by
  classical
  refine le_antisymm ?_ (LinearMap.range_le_ker_iff.mpr (stepInsertMap_comp_twoStepRelMap _ n))
  have hsingle_mod : ∀ (k : ℕ) (f : FIOrderedHom.MonoFIOrderedHom d k (n + 2))
      (hk : k ≤ n + 1) (i : Fin (n + 2)) (j : Fin d)
      (g : FIOrderedHom.MonoFIOrderedHom d k (n + 1))
      (hfg : (FIOrderedHom.insertAt (n + 1) i j).comp g.val = f.val) (w : W.obj k),
      let j₀ := (f.val.exists_colList_ne_nil hk).choose
      have hj₀ : f.val.colList j₀ ≠ [] := (f.val.exists_colList_ne_nil hk).choose_spec
      let i₀ := (f.val.colList j₀).getLast hj₀
      have hmono₀ : StrictMono (f.val.peelLast j₀ hj₀).emb := fun a b hab ↦ by
        have hlt := f.property hab; rw [← f.val.insertAt_comp_peelLast j₀ hj₀] at hlt
        simpa [FIOrderedHom.comp_emb, FIOrderedHom.insertAt_emb] using
          (Fin.succAbove_lt_succAbove_iff (p := i₀)).mp hlt
      Finsupp.single (i, j) (freeModOfFB.ofSingle W g w) -
          Finsupp.single (i₀, j₀) (freeModOfFB.ofSingle W ⟨f.val.peelLast j₀ hj₀, hmono₀⟩ w) ∈
        LinearMap.range (twoStepRelMap (freeModOfFB R d W) n) := by
    intro k f hk i j g hfg w j₀ hj₀ i₀ hmono₀
    obtain ⟨hj, hi, hg⟩ := FIOrderedHom.eq_insertAt_comp_iff hfg
    by_cases hjj : j₀ = j
    · have heq : (i, j) = (i₀, j₀) ∧ g = ⟨f.val.peelLast j₀ hj₀, hmono₀⟩ := by
        subst hjj; exact ⟨Prod.ext hi rfl, Subtype.ext hg⟩
      rw [heq.1, heq.2, sub_self]; exact Submodule.zero_mem _
    · obtain ⟨hii, h₀, hg_eq, hf₀_eq⟩ := FIOrderedHom.peelLast_peelLast_comm f.val hjj hj₀ hj
      have hmono_h : StrictMono h₀.emb := fun a b hab ↦ by
        have hlt := g.property hab; rw [hg, hg_eq] at hlt
        simpa [FIOrderedHom.comp_emb, FIOrderedHom.insertAt_emb] using
          (Fin.succAbove_lt_succAbove_iff (p := FIOrderedHom.succAbovePre hii)).mp hlt
      let h : FIOrderedHom.MonoFIOrderedHom d k n := ⟨h₀, hmono_h⟩
      let idx : TwoStepIdx d n := ⟨((i₀, i), (j₀, j)), ⟨hi.symm ▸ hii, hjj⟩⟩
      refine ⟨Finsupp.single idx (freeModOfFB.ofSingle W h w), ?_⟩
      rw [twoStepRelMap_single, freeModOfFB_map_ofSingle, freeModOfFB_map_ofSingle]
      have hfac1 : FIOrderedHom.factorMonoRight
          ((FIOrderedHom.insertAt n (FIOrderedHom.succAbovePre idx.property.1) j₀).comp h.val) =
          (g, 1) := by
        have hcomp : (FIOrderedHom.insertAt n
            (FIOrderedHom.succAbovePre idx.property.1) j₀).comp h.val =
            g.val.comp (FIOrderedHom.ofPerm d 1) := by
          rw [FIOrderedHom.ofPerm_one, FIOrderedHom.comp_id, hg]
          have heq_pre : FIOrderedHom.succAbovePre idx.property.1 =
              FIOrderedHom.succAbovePre hii := by
            apply Fin.succAbove_right_injective (p := idx.val.1.2)
            rw [FIOrderedHom.succAbove_succAbovePre, show idx.val.1.2 = (f.val.colList j).getLast hj
              from hi, FIOrderedHom.succAbove_succAbovePre]
          rw [heq_pre, ← hg_eq]
        rw [hcomp]; exact FIOrderedHom.factorMonoRight_comp_ofPerm g 1
      let g₀ : FIOrderedHom.MonoFIOrderedHom d k (n + 1) := ⟨f.val.peelLast j₀ hj₀, hmono₀⟩
      have hfac2 : FIOrderedHom.factorMonoRight
          ((FIOrderedHom.insertAt n (FIOrderedHom.succAbovePre idx.property.1.symm) j).comp h.val) =
          (g₀, 1) := by
        have hcomp :
            (FIOrderedHom.insertAt n (FIOrderedHom.succAbovePre idx.property.1.symm) j).comp h.val =
              g₀.val.comp (FIOrderedHom.ofPerm d 1) := by
          rw [FIOrderedHom.ofPerm_one, FIOrderedHom.comp_id]
          have heq_pre :
              FIOrderedHom.succAbovePre idx.property.1.symm =
                  FIOrderedHom.succAbovePre hii.symm := by
            apply Fin.succAbove_right_injective (p := i₀)
            rw [FIOrderedHom.succAbove_succAbovePre, FIOrderedHom.succAbove_succAbovePre]
            exact hi
          rw [heq_pre, ← hf₀_eq]
        rw [hcomp]; exact FIOrderedHom.factorMonoRight_comp_ofPerm g₀ 1
      rw [hfac1, hfac2]; simp [idx, g₀]
  let canonLin (k : ℕ) (f : FIOrderedHom.MonoFIOrderedHom d k (n + 2)) :
      W.obj k →ₗ[R] (Fin (n + 2) × Fin d →₀ (freeModOfFB R d W).obj (n + 1)) :=
    if hk : k ≤ n + 1 then
      let j₀ := (f.val.exists_colList_ne_nil hk).choose
      have hj₀ : f.val.colList j₀ ≠ [] := (f.val.exists_colList_ne_nil hk).choose_spec
      let i₀ := (f.val.colList j₀).getLast hj₀
      have hmono₀ : StrictMono (f.val.peelLast j₀ hj₀).emb := fun a b hab ↦ by
        have hlt := f.property hab; rw [← f.val.insertAt_comp_peelLast j₀ hj₀] at hlt
        simpa [FIOrderedHom.comp_emb, FIOrderedHom.insertAt_emb] using
          (Fin.succAbove_lt_succAbove_iff (p := i₀)).mp hlt
      let emb1 : W.obj k →ₗ[R] (freeModOfFB R d W).obj (n + 1) :=
        (DirectSum.lof R ℕ (fun r ↦ FIOrderedHom.MonoFIOrderedHom d r (n + 1) →₀ W.obj r) k).comp
          (Finsupp.lsingle ⟨f.val.peelLast j₀ hj₀, hmono₀⟩)
      (Finsupp.lsingle (i₀, j₀)).comp emb1
    else 0
  let Rmap : (Fin (n + 2) × Fin d →₀ (freeModOfFB R d W).obj (n + 1)) →ₗ[R]
      (Fin (n + 2) × Fin d →₀ (freeModOfFB R d W).obj (n + 1)) :=
    Finsupp.lsum R fun p : Fin (n + 2) × Fin d ↦
      freeModOfFB.desc W fun k g ↦
        canonLin k ⟨(FIOrderedHom.insertAt (n + 1) p.1 p.2).comp g.val,
          strictMono_insertAt_comp p.1 p.2 g⟩
  let Smap : (freeModOfFB R d W).obj (n + 2) →ₗ[R]
      (Fin (n + 2) × Fin d →₀ (freeModOfFB R d W).obj (n + 1)) :=
    freeModOfFB.desc W fun k f ↦ canonLin k f
  have hR_single : ∀ (p : Fin (n + 2) × Fin d) (k : ℕ)
      (e : FIOrderedHom.MonoFIOrderedHom d k (n + 1)) (w : W.obj k),
      Rmap (Finsupp.single p (freeModOfFB.ofSingle W e w)) =
        canonLin k ⟨(FIOrderedHom.insertAt (n + 1) p.1 p.2).comp e.val,
          strictMono_insertAt_comp p.1 p.2 e⟩ w := fun p k e w ↦ by
    dsimp only [Rmap]; rw [Finsupp.lsum_single, freeModOfFB.desc_ofSingle]
  have hS_single : ∀ (k : ℕ) (f : FIOrderedHom.MonoFIOrderedHom d k (n + 2)) (w : W.obj k),
      Smap (freeModOfFB.ofSingle W f w) = canonLin k f w := fun k f w ↦
    freeModOfFB.desc_ofSingle W (fun k f ↦ canonLin k f) f w
  have hdiff : ∀ z : Fin (n + 2) × Fin d →₀ (freeModOfFB R d W).obj (n + 1),
      z - Rmap z ∈ LinearMap.range (twoStepRelMap (freeModOfFB R d W) n) := fun z ↦ by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z₁ z₂ h₁ h₂ =>
      have : (z₁ + z₂) - Rmap (z₁ + z₂) = (z₁ - Rmap z₁) + (z₂ - Rmap z₂) := by
        rw [map_add]; abel
      rw [this]; exact Submodule.add_mem _ h₁ h₂
    | single p x =>
      refine freeModOfFB_induction
        (P := fun y ↦ Finsupp.single p y - Rmap (Finsupp.single p y) ∈
          LinearMap.range (twoStepRelMap (freeModOfFB R d W) n)) W (by simp)
        (fun x₁ x₂ h₁ h₂ ↦ by
          have : Finsupp.single p (x₁ + x₂) - Rmap (Finsupp.single p (x₁ + x₂)) =
              (Finsupp.single p x₁ - Rmap (Finsupp.single p x₁)) +
              (Finsupp.single p x₂ - Rmap (Finsupp.single p x₂)) := by
            simp only [Finsupp.single_add, map_add]; abel
          rw [this]; exact Submodule.add_mem _ h₁ h₂) (fun k e w ↦ ?_) x
      have hk : k ≤ n + 1 := e.val.le_of_hom
      let f : FIOrderedHom.MonoFIOrderedHom d k (n + 2) :=
        ⟨(FIOrderedHom.insertAt (n + 1) p.1 p.2).comp e.val, strictMono_insertAt_comp p.1 p.2 e⟩
      rw [hR_single p k e w]
      have hcanon : canonLin k f w =
          let j₀ := (f.val.exists_colList_ne_nil hk).choose
          have hj₀ : f.val.colList j₀ ≠ [] := (f.val.exists_colList_ne_nil hk).choose_spec
          let i₀ := (f.val.colList j₀).getLast hj₀
          have hmono₀ : StrictMono (f.val.peelLast j₀ hj₀).emb := fun a b hab ↦ by
            have hlt := f.property hab; rw [← f.val.insertAt_comp_peelLast j₀ hj₀] at hlt
            simpa [FIOrderedHom.comp_emb, FIOrderedHom.insertAt_emb] using
              (Fin.succAbove_lt_succAbove_iff (p := i₀)).mp hlt
          Finsupp.single (i₀, j₀) (freeModOfFB.ofSingle W ⟨f.val.peelLast j₀ hj₀, hmono₀⟩ w) := by
        simp only [canonLin, hk, ↓reduceDIte]; rfl
      rw [show canonLin k ⟨(FIOrderedHom.insertAt (n + 1) p.1 p.2).comp e.val, _⟩ w =
        canonLin k f w from rfl, hcanon]
      exact hsingle_mod k f hk p.1 p.2 e rfl w
  have hR_eq : ∀ z : Fin (n + 2) × Fin d →₀ (freeModOfFB R d W).obj (n + 1),
      Rmap z = Smap (stepInsertMap (freeModOfFB R d W) (n + 1) z) := fun z ↦ by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | single p x =>
      refine freeModOfFB_induction
        (P := fun y ↦ Rmap (Finsupp.single p y) =
          Smap (stepInsertMap (freeModOfFB R d W) (n + 1) (Finsupp.single p y))) W (by simp)
        (fun _ _ h₁ h₂ ↦ by simp [Finsupp.single_add, map_add, h₁, h₂]) (fun k e w ↦ ?_) x
      rw [hR_single p k e w, stepInsertMap_single, freeModOfFB_map_ofSingle]
      let f : FIOrderedHom.MonoFIOrderedHom d k (n + 2) :=
        ⟨(FIOrderedHom.insertAt (n + 1) p.1 p.2).comp e.val, strictMono_insertAt_comp p.1 p.2 e⟩
      have hfac : ((FIOrderedHom.insertAt (n + 1) p.1 p.2).comp e.val).factorMonoRight =
          (f, 1) := by
        have : (FIOrderedHom.insertAt (n + 1) p.1 p.2).comp e.val =
            f.val.comp (FIOrderedHom.ofPerm d 1) := by simp [f]
        rw [this]; exact FIOrderedHom.factorMonoRight_comp_ofPerm f 1
      rw [hfac, one_smul, hS_single k f w]
  intro z hz
  have hRz : Rmap z = 0 := by rw [hR_eq z, LinearMap.mem_ker.mp hz, map_zero]
  simpa [hRz] using hdiff z

/-- The quotient one-step insertion map induced on
`(Fin (n + 2) × Fin d →₀ U.obj (n + 1)) ⧸ LinearMap.range (twoStepRelMap U n) → U.obj (n + 2)`. -/
@[expose] noncomputable def stepInsertQuotMap (U : FIOrderedModule.{u, v} R d) (n : ℕ) :
    ((Fin (n + 2) × Fin d →₀ U.obj (n + 1)) ⧸ LinearMap.range (twoStepRelMap U n)) →ₗ[R]
      U.obj (n + 2) :=
  Submodule.liftQ (LinearMap.range (twoStepRelMap U n)) (stepInsertMap U (n + 1))
    (LinearMap.range_le_ker_iff.mpr (stepInsertMap_comp_twoStepRelMap U n))

@[simp, grind =] lemma stepInsertQuotMap_mk (U : FIOrderedModule.{u, v} R d) (n : ℕ)
    (z : Fin (n + 2) × Fin d →₀ U.obj (n + 1)) :
    stepInsertQuotMap U n (Submodule.Quotient.mk z) = stepInsertMap U (n + 1) z := rfl

/-- Snake-lemma isomorphism: given a degreewise surjective presentation
`φ : freeModOfFB R d W ↠ U` with `Subsingleton (W.obj (n + 2))`, the kernel of
`stepInsertQuotMap U n` is $R$-linearly isomorphic to the cokernel of
`stepInsertMap φ.ker.toFIOrderedModule (n + 1)`. -/
noncomputable def kerStepInsertQuotMapEquiv {W : FBModule.{u, w} R}
    {U : FIOrderedModule.{u, v} R d} (φ : Hom (freeModOfFB R d W) U)
    (hsurj : ∀ m, Function.Surjective (φ.app m)) (n : ℕ)
    (hW : Subsingleton (W.obj (n + 2))) :
    LinearMap.ker (stepInsertQuotMap U n) ≃ₗ[R]
      (φ.ker.toFIOrderedModule.obj (n + 2) ⧸
        LinearMap.range (stepInsertMap φ.ker.toFIOrderedModule (n + 1))) := by
  let F := freeModOfFB R d W
  let K := φ.ker.toFIOrderedModule
  have hF_surj : Function.Surjective (stepInsertMap F (n + 1)) :=
    surjective_stepInsertMap_freeModOfFB W (n + 1) hW
  have hF_exact : LinearMap.ker (stepInsertMap F (n + 1)) =
      LinearMap.range (twoStepRelMap F n) :=
    ker_stepInsertMap_freeModOfFB_eq_range_twoStepRelMap W n
  have hwell : ∀ (x₁ x₂ : Fin (n + 2) × Fin d →₀ F.obj (n + 1)),
      stepInsertMap F (n + 1) x₁ = stepInsertMap F (n + 1) x₂ →
      (Submodule.Quotient.mk (stepDomMap φ (n + 1) x₁) :
        (Fin (n + 2) × Fin d →₀ U.obj (n + 1)) ⧸ LinearMap.range (twoStepRelMap U n)) =
      Submodule.Quotient.mk (stepDomMap φ (n + 1) x₂) := fun x₁ x₂ h ↦ by
    rw [Submodule.Quotient.eq, ← map_sub]
    have hker : x₁ - x₂ ∈ LinearMap.ker (stepInsertMap F (n + 1)) := by
      rw [LinearMap.mem_ker, map_sub, h, sub_self]
    rw [hF_exact] at hker; obtain ⟨t, ht⟩ := hker
    rw [← ht, twoStepRelMap_naturality]; exact ⟨_, rfl⟩
  let liftF (k : K.obj (n + 2)) : Fin (n + 2) × Fin d →₀ F.obj (n + 1) := (hF_surj k.val).choose
  have hliftF : ∀ k : K.obj (n + 2), stepInsertMap F (n + 1) (liftF k) = k.val :=
    fun k ↦ (hF_surj k.val).choose_spec
  let δ₀ : K.obj (n + 2) →ₗ[R] LinearMap.ker (stepInsertQuotMap U n) :=
    { toFun := fun k ↦
        ⟨Submodule.Quotient.mk (stepDomMap φ (n + 1) (liftF k)), by
          rw [LinearMap.mem_ker, stepInsertQuotMap_mk, ← stepInsertMap_naturality, hliftF k]
          exact k.property⟩
      map_add' := fun k₁ k₂ ↦ Subtype.ext <| by
        change Submodule.Quotient.mk (stepDomMap φ (n + 1) (liftF (k₁ + k₂))) =
          Submodule.Quotient.mk (stepDomMap φ (n + 1) (liftF k₁)) +
          Submodule.Quotient.mk (stepDomMap φ (n + 1) (liftF k₂))
        rw [← Submodule.Quotient.mk_add, ← map_add]
        exact hwell _ _ (by rw [map_add, hliftF, hliftF, hliftF]; rfl)
      map_smul' := fun r k ↦ Subtype.ext <| by
        change Submodule.Quotient.mk (stepDomMap φ (n + 1) (liftF (r • k))) =
          r • Submodule.Quotient.mk (stepDomMap φ (n + 1) (liftF k))
        rw [← Submodule.Quotient.mk_smul, ← map_smul]
        exact hwell _ _ (by rw [map_smul, hliftF, hliftF]; rfl) }
  have hinc_comp : ∀ z : Fin (n + 2) × Fin d →₀ K.obj (n + 1),
      stepDomMap φ (n + 1) (stepDomMap φ.ker.inclusionHom (n + 1) z) = 0 := fun z ↦ by
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
    | single p x =>
      simp only [stepDomMap, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
      have hx0 : φ.app (n + 1) x.val = 0 := x.property
      change Finsupp.single p (φ.app (n + 1) x.val) = 0
      rw [hx0, Finsupp.single_zero]
  have hδ₀_ker : LinearMap.range (stepInsertMap K (n + 1)) ≤ LinearMap.ker δ₀ := by
    rintro k ⟨z, rfl⟩
    rw [LinearMap.mem_ker]; apply Subtype.ext
    change Submodule.Quotient.mk (stepDomMap φ (n + 1) (liftF (stepInsertMap K (n + 1) z))) = 0
    have hzF_ins : stepInsertMap F (n + 1) (stepDomMap φ.ker.inclusionHom (n + 1) z) =
        (stepInsertMap K (n + 1) z).val :=
      (stepInsertMap_naturality φ.ker.inclusionHom (n + 1) z).symm
    rw [hwell (liftF (stepInsertMap K (n + 1) z)) (stepDomMap φ.ker.inclusionHom (n + 1) z)
      (by rw [hliftF, hzF_ins]), hinc_comp z, Submodule.Quotient.mk_zero]
  let δ : (K.obj (n + 2) ⧸ LinearMap.range (stepInsertMap K (n + 1))) →ₗ[R]
      LinearMap.ker (stepInsertQuotMap U n) := Submodule.liftQ _ δ₀ hδ₀_ker
  have hmapR_surj : ∀ {α : Type} (m : ℕ) (z : α →₀ U.obj m),
      ∃ x : α →₀ F.obj m, Finsupp.mapRange.linearMap (φ.app m) x = z := fun m z ↦ by
    induction z using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ h₁ h₂ =>
      obtain ⟨a, ha⟩ := h₁; obtain ⟨b, hb⟩ := h₂
      exact ⟨a + b, by rw [map_add, ha, hb]⟩
    | single p y =>
      obtain ⟨x, rfl⟩ := hsurj m y
      exact ⟨Finsupp.single p x, by simp [Finsupp.mapRange.linearMap_apply]⟩
  have hδ_bij : Function.Bijective δ := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq; obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [LinearMap.mem_ker] at hq
      have hmk0 : (Submodule.Quotient.mk (stepDomMap φ (n + 1) (liftF k)) :
          (Fin (n + 2) × Fin d →₀ U.obj (n + 1)) ⧸ LinearMap.range (twoStepRelMap U n)) = 0 :=
        congrArg Subtype.val hq
      rw [Submodule.Quotient.mk_eq_zero] at hmk0; obtain ⟨t, ht⟩ := hmk0
      obtain ⟨tF, rfl⟩ := hmapR_surj (α := TwoStepIdx d n) n t
      let x' := liftF k - twoStepRelMap F n tF
      have hx'_φ : stepDomMap φ (n + 1) x' = 0 := by
        rw [map_sub, twoStepRelMap_naturality, ht, sub_self]
      have hx'_ins : stepInsertMap F (n + 1) x' = k.val := by
        rw [map_sub, hliftF]
        have h0 : stepInsertMap F (n + 1) (twoStepRelMap F n tF) = 0 :=
          congrArg (fun L ↦ L tF) (stepInsertMap_comp_twoStepRelMap F n)
        rw [h0, sub_zero]
      have hx'_mem : ∀ p, x' p ∈ φ.ker.carrier (n + 1) := fun p ↦ by
        rw [Hom.ker_carrier, LinearMap.mem_ker]
        have h0 : (stepDomMap φ (n + 1) x') p = 0 := by rw [hx'_φ]; rfl
        simpa [stepDomMap, Finsupp.mapRange.linearMap_apply] using h0
      let zK : Fin (n + 2) × Fin d →₀ K.obj (n + 1) :=
        { support := x'.support
          toFun := fun p ↦ ⟨x' p, hx'_mem p⟩
          mem_support_toFun := fun p ↦ by
            simp only [Finsupp.mem_support_iff, ne_eq]
            exact not_congr ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩ }
      have hzK_eq : stepInsertMap K (n + 1) zK = k := by
        apply Subtype.ext
        have hinc : stepDomMap φ.ker.inclusionHom (n + 1) zK = x' := by ext p; rfl
        have hnat := stepInsertMap_naturality φ.ker.inclusionHom (n + 1) zK
        rw [hinc, hx'_ins] at hnat; exact hnat
      rw [Submodule.Quotient.mk_eq_zero]; exact ⟨zK, hzK_eq⟩
    · rintro ⟨q, hq⟩
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨x, rfl⟩ := hmapR_surj (α := Fin (n + 2) × Fin d) (n + 1) u
      have hk : stepInsertMap F (n + 1) x ∈ φ.ker.carrier (n + 2) := by
        rw [Hom.ker_carrier, LinearMap.mem_ker, stepInsertMap_naturality]; exact hq
      let k : K.obj (n + 2) := ⟨stepInsertMap F (n + 1) x, hk⟩
      refine ⟨Submodule.Quotient.mk k, Subtype.ext ?_⟩
      change Submodule.Quotient.mk (stepDomMap φ (n + 1) (liftF k)) =
        Submodule.Quotient.mk (stepDomMap φ (n + 1) x)
      exact hwell _ _ (hliftF k)
  exact (LinearEquiv.ofBijective δ hδ_bij).symm

/-- **Kernel Generation Criterion**: if `φ : freeModOfFB R d W ↠ U` is degreewise surjective,
`W` is generated in degree $\le N + 1$, and `ker (stepInsertQuotMap U n) = ⊥` for all $n \ge N$,
then `ker φ` is generated in degree $\le N + 1$. -/
theorem ker_isGeneratedInDegreeLE_of_ker_stepInsertQuotMap_eq_bot
    {W : FBModule.{u, w} R} {U : FIOrderedModule.{u, v} R d}
    (φ : Hom (freeModOfFB R d W) U) (hsurj : ∀ m, Function.Surjective (φ.app m))
    (N : ℕ) (hW : W.IsGeneratedInDegreeLE (N + 1))
    (hker : ∀ n ≥ N, LinearMap.ker (stepInsertQuotMap U n) = ⊥) :
    φ.ker.toFIOrderedModule.IsGeneratedInDegreeLE (N + 1) := by
  rw [isGeneratedInDegreeLE_iff_step_span]
  intro m hm; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hge : N + n ≥ N := Nat.le_add_right N n
  have e := kerStepInsertQuotMapEquiv φ hsurj (N + n) (hW (N + n + 2) (by omega))
  have hbot : Subsingleton (LinearMap.ker (stepInsertQuotMap U (N + n))) := by
    rw [hker (N + n) hge]; infer_instance
  have hqsub : Subsingleton (φ.ker.toFIOrderedModule.obj (N + n + 2) ⧸
      LinearMap.range (stepInsertMap φ.ker.toFIOrderedModule (N + n + 1))) :=
    e.symm.toEquiv.subsingleton
  have htop : LinearMap.range (stepInsertMap φ.ker.toFIOrderedModule (N + n + 1)) = ⊤ := by
    rw [eq_top_iff]; intro y _
    exact (Submodule.Quotient.mk_eq_zero _).mp (@Subsingleton.elim _ hqsub _ 0)
  have hcast : N + 1 + n = N + n + 1 := by omega
  rw [← LinearMap.range_eq_top, hcast]; exact htop

/-- **Finite Presentation Criterion**: over a Noetherian commutative ring $R$, if
`φ : freeModOfFB R d W ↠ U` is degreewise surjective with `W` finitely generated in degree
$\le N + 1$, and `ker (stepInsertQuotMap U n) = ⊥` for all $n \ge N$, then $U$ is presented in
degree $\le N + 1$. -/
theorem isPresentedInDegreeLE_of_ker_stepInsertQuotMap_eq_bot [IsNoetherianRing R]
    {W : FBModule.{u, v} R} {U : FIOrderedModule.{u, v} R d}
    (φ : Hom (freeModOfFB R d W) U) (hsurj : ∀ m, Function.Surjective (φ.app m))
    (N : ℕ) (hWfg : W.IsFinitelyGenerated) (hWdeg : W.IsGeneratedInDegreeLE (N + 1))
    (hker : ∀ n ≥ N, LinearMap.ker (stepInsertQuotMap U n) = ⊥) :
    U.IsPresentedInDegreeLE (N + 1) := by
  have hKdeg := ker_isGeneratedInDegreeLE_of_ker_stepInsertQuotMap_eq_bot φ hsurj N hWdeg hker
  have hKfin : ∀ m, Module.Finite R (φ.ker.toFIOrderedModule.obj m) := fun m ↦ by
    have := freeModOfFB_isFiniteDegree (d := d) W hWfg.2 m
    exact (inferInstance : Module.Finite R (φ.ker.carrier m))
  let V : FBModule.{u, v} R := φ.ker.toFIOrderedModule.toFBModule.truncate (N + 1)
  let ψK : Hom (freeModOfFB R d V) φ.ker.toFIOrderedModule :=
    (freeModOfFBHomEquiv V φ.ker.toFIOrderedModule).symm
      (φ.ker.toFIOrderedModule.toFBModule.truncateIncl (N + 1))
  have hψK_surj : ∀ m, Function.Surjective (ψK.app m) := fun m ↦ by
    rw [← LinearMap.range_eq_top]
    refine top_unique ((hKdeg m).symm.le.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨k, hk, f, x, rfl⟩
    obtain ⟨v, hv⟩ :=
      φ.ker.toFIOrderedModule.toFBModule.truncateIncl_surjective_of_le (N + 1) hk x
    let p := f.factorMonoRight
    refine ⟨freeModOfFB.ofSingle V p.1 (p.2 • v), ?_⟩
    simp only [ψK, freeModOfFBHomEquiv_symm_ofSingle,
      (φ.ker.toFIOrderedModule.toFBModule.truncateIncl (N + 1)).map_smul', hv]
    change φ.ker.toFIOrderedModule.map p.1.val
        (φ.ker.toFIOrderedModule.map (FIOrderedHom.ofPerm d p.2) x) =
      φ.ker.toFIOrderedModule.map f x
    rw [← φ.ker.toFIOrderedModule.map_comp, FIOrderedHom.factorMonoRight_comp]
  let ψ : Hom (freeModOfFB R d V) (freeModOfFB R d W) := φ.ker.inclusionHom.comp ψK
  refine ⟨V, W, φ, ψ,
    φ.ker.toFIOrderedModule.toFBModule.truncate_isFinitelyGenerated (N + 1) (fun m _ ↦ hKfin m),
    hWfg, φ.ker.toFIOrderedModule.toFBModule.truncate_isGeneratedInDegreeLE (N + 1), hWdeg,
    hsurj, fun m ↦ ?_⟩
  ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker, ψ, Hom.comp_app]
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [← hv]; exact (ψK.app m v).property
  · obtain ⟨v, hv⟩ := hψK_surj m ⟨x, hx⟩; exact ⟨v, congrArg Subtype.val hv⟩

/-- **Obstruction to Bounded Kernel Generation**: if `φ : freeModOfFB R d W ↠ U` is degreewise
surjective, `Subsingleton (W.obj (n + 2))`, and `ker (stepInsertQuotMap U n) ≠ ⊥`, then `ker φ`
is NOT generated in degree $\le n + 1$. -/
theorem not_ker_isGeneratedInDegreeLE_of_ker_stepInsertQuotMap_ne_bot
    {W : FBModule.{u, w} R} {U : FIOrderedModule.{u, v} R d}
    (φ : Hom (freeModOfFB R d W) U) (hsurj : ∀ m, Function.Surjective (φ.app m))
    (n : ℕ) (hW : Subsingleton (W.obj (n + 2)))
    (hker : LinearMap.ker (stepInsertQuotMap U n) ≠ ⊥) :
    ¬ φ.ker.toFIOrderedModule.IsGeneratedInDegreeLE (n + 1) := by
  intro hgen
  have hstep := (isGeneratedInDegreeLE_iff_step_span φ.ker.toFIOrderedModule (n + 1)).mp hgen
    (n + 1) le_rfl
  have hqsub : Subsingleton (φ.ker.toFIOrderedModule.obj (n + 2) ⧸
      LinearMap.range (stepInsertMap φ.ker.toFIOrderedModule (n + 1))) :=
    ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [Submodule.Quotient.eq]; exact hstep (x - y)⟩
  have hkersub : Subsingleton (LinearMap.ker (stepInsertQuotMap U n)) :=
    (kerStepInsertQuotMapEquiv φ hsurj n hW).toEquiv.subsingleton
  apply hker; rw [Submodule.eq_bot_iff]; intro x hx
  exact congrArg Subtype.val (@Subsingleton.elim _ hkersub ⟨x, hx⟩ 0)

/-- **Infinite Presentation Obstruction**: over a Noetherian commutative ring $R$, if $U$ is a
finitely generated $\mathrm{FI}_{d,o}$-module such that `ker (stepInsertQuotMap U n) ≠ ⊥` for
arbitrarily large $n$, then $U$ is NOT finitely presented. -/
theorem not_isFinitelyPresented_of_frequently_ker_stepInsertQuotMap_ne_bot [IsNoetherianRing R]
    {U : FIOrderedModule.{u, v} R d} (hUfg : U.IsFinitelyGenerated)
    (hfreq : ∀ N, ∃ n ≥ N, LinearMap.ker (stepInsertQuotMap U n) ≠ ⊥) :
    ¬ U.IsFinitelyPresented := by
  intro hfp
  obtain ⟨W, φ, hWfg, hsurj⟩ := hUfg
  have hKfg := ker_isFinitelyGenerated_of_isFinitelyPresented hfp hWfg φ hsurj
  rw [isFinitelyGenerated_iff_finite_and_generatedInDegreeLE] at hKfg
  obtain ⟨_, mK, hmK⟩ := hKfg
  obtain ⟨⟨mW, hmW⟩, _⟩ := hWfg
  obtain ⟨n, hn, hker⟩ := hfreq (max mK mW)
  exact not_ker_isGeneratedInDegreeLE_of_ker_stepInsertQuotMap_ne_bot φ hsurj n
    (hmW (n + 2) (by omega)) hker (hmK.mono (by omega))

end TwoStep

end FIOrderedModule

end RepresentationStability
