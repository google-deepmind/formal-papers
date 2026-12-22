module

public import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.MinimalCube
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber

import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Existence and Triviality of Minimal Kan Fibrations

This module proves:
1. `SSet.exists_minimalSubfibration`: every Kan fibration `p : E ⟶ B` contains a minimal
   subfibration `M ⊆ E` that is a fiberwise strong deformation retract of `E` over `B`.
2. `SSet.isIso_of_fiberwiseHomotopy_id`: any fiberwise endomorphism of a minimal Kan fibration
   fiberwise homotopic to the identity is an isomorphism.
3. `SSet.minimalFibration_iso_prod_stdSimplex`: every minimal Kan fibration over `Δ[n]` is
   isomorphic over `Δ[n]` to `F ⊗ Δ[n]`.
4. `SSet.nonempty_fiber_iso_of_π₀_eq`: fibers of a minimal Kan fibration over vertices in the
   same connected component of the base are isomorphic.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty
  HomotopicalAlgebra Opposite
open scoped Simplicial

namespace SSet

open modelCategoryQuillen

section Existence

/-- Auxiliary data for building the minimal subfibration `M` inductively by dimension. -/
private noncomputable def minSubStep {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    ℕ → E.Subcomplex
  | 0 =>
    let r : Setoid (E _⦋0⦌) :=
      { r := fun x y ↦ FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm x) (yonedaEquiv.symm y)
        iseqv := ⟨fun _ ↦ .refl p _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }
    ⨆ (c : Quotient r), Subcomplex.ofSimplex (Quotient.out c)
  | n + 1 =>
    let Mprev := minSubStep p n
    let C := { x : E _⦋n + 1⦌ // Subcomplex.range (∂Δ[n + 1].ι ≫ yonedaEquiv.symm x) ≤ Mprev }
    let r : Setoid C :=
      { r := fun x y ↦ FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm x.val)
          (yonedaEquiv.symm y.val)
        iseqv := ⟨fun _ ↦ .refl p _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }
    Mprev ⊔ ⨆ (c : Quotient r),
      @ite _ (∃ y : C, r.r y (Quotient.out c) ∧ y.val ∈ Mprev.obj (op ⦋n + 1⦌))
        (Classical.propDecidable _) ⊥ (Subcomplex.ofSimplex (Quotient.out c).val)

private lemma minSubStep_mono {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] {m n : ℕ} (h : m ≤ n) :
    minSubStep p m ≤ minSubStep p n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans le_sup_left

private lemma ofSimplex_mem_of_lt {E : SSet.{u}} {A : E.Subcomplex} {n k : ℕ}
    {x : E _⦋n⦌} (hx : Subcomplex.range (∂Δ[n].ι ≫ yonedaEquiv.symm x) ≤ A)
    {y : E _⦋k⦌} (hy : y ∈ (Subcomplex.ofSimplex x).obj (op ⦋k⦌)) (hkn : k < n) :
    y ∈ A.obj (op ⦋k⦌) := by
  rw [Subcomplex.mem_ofSimplex_obj_iff] at hy
  obtain ⟨θ, hθ⟩ := hy
  have hns : ¬ Function.Surjective (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm θ)) := by
    intro hsurj
    have hcard := Fintype.card_le_of_surjective _ hsurj
    simp only [Fintype.card_fin] at hcard
    omega
  have hmem : stdSimplex.objEquiv.symm θ ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋k⦌) :=
    hns
  have hval :
      (∂Δ[n].ι ≫ yonedaEquiv.symm x).app (op ⦋k⦌) ⟨stdSimplex.objEquiv.symm θ, hmem⟩ = y := by
    rw [← hθ]
    change (yonedaEquiv.symm x).app (op ⦋k⦌) (stdSimplex.objEquiv.symm θ) = E.map θ.op x
    exact SSet.yonedaEquiv_symm_app_objEquiv_symm x θ
  exact hx (op ⦋k⦌) ⟨⟨stdSimplex.objEquiv.symm θ, hmem⟩, hval⟩

private lemma ofSimplex_mem_eq_self_or_mem {E : SSet.{u}} {A : E.Subcomplex} {n : ℕ}
    {x : E _⦋n⦌} (hx : Subcomplex.range (∂Δ[n].ι ≫ yonedaEquiv.symm x) ≤ A)
    {y : E _⦋n⦌} (hy : y ∈ (Subcomplex.ofSimplex x).obj (op ⦋n⦌)) :
    y = x ∨ y ∈ A.obj (op ⦋n⦌) := by
  rw [Subcomplex.mem_ofSimplex_obj_iff] at hy
  obtain ⟨θ, hθ⟩ := hy
  by_cases hsurj : Function.Surjective (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm θ))
  · left
    have hbij : Function.Bijective (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm θ)) :=
      ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
    have hθid : θ = 𝟙 ⦋n⦌ := by
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext i
      have hmono := (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm θ)).monotone
      have hstrict : StrictMono (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm θ)) :=
        hmono.strictMono_of_injective hbij.1
      have hge : ∀ a : Fin (n + 1),
          (a : ℕ) ≤ (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm θ) a : ℕ) := by
        intro a
        induction a using Fin.induction with
        | zero => exact Nat.zero_le _
        | succ a iha =>
          have hlt : stdSimplex.asOrderHom (stdSimplex.objEquiv.symm θ) a.castSucc <
              stdSimplex.asOrderHom (stdSimplex.objEquiv.symm θ) a.succ :=
            hstrict a.castSucc_lt_succ
          exact Nat.succ_le_of_lt (lt_of_le_of_lt iha hlt)
      have hle : ∀ a : Fin (n + 1),
          (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm θ) a : ℕ) ≤ (a : ℕ) := by
        intro a
        induction a using Fin.reverseInduction with
        | last => exact Nat.le_of_lt_succ (stdSimplex.asOrderHom _ _).isLt
        | cast a iha =>
          have hlt : stdSimplex.asOrderHom (stdSimplex.objEquiv.symm θ) a.castSucc <
              stdSimplex.asOrderHom (stdSimplex.objEquiv.symm θ) a.succ :=
            hstrict a.castSucc_lt_succ
          have : (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm θ) a.castSucc : ℕ) <
              (a : ℕ) + 1 := lt_of_lt_of_le hlt iha
          simp only [Fin.val_castSucc]
          omega
      exact Fin.ext (le_antisymm (hle i) (hge i))
    rw [← hθ, hθid, op_id, CategoryTheory.Functor.map_id]; rfl
  · right
    have hmem : stdSimplex.objEquiv.symm θ ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋n⦌) :=
      hsurj
    have hval :
        (∂Δ[n].ι ≫ yonedaEquiv.symm x).app (op ⦋n⦌) ⟨stdSimplex.objEquiv.symm θ, hmem⟩ = y := by
      rw [← hθ]
      exact SSet.yonedaEquiv_symm_app_objEquiv_symm x θ
    exact hx (op ⦋n⦌) ⟨⟨stdSimplex.objEquiv.symm θ, hmem⟩, hval⟩

private lemma minSubStep_eq_of_le {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] {k n : ℕ}
    (hkn : k ≤ n) :
    (minSubStep p n).obj (op ⦋k⦌) = (minSubStep p k).obj (op ⦋k⦌) := by
  induction hkn with
  | refl => rfl
  | @step m hkm ih =>
    apply Set.Subset.antisymm _ (minSubStep_mono p (Nat.le_succ_of_le hkm) (op ⦋k⦌))
    intro y hy
    rw [← ih]
    dsimp only [minSubStep] at hy
    rcases hy with hy | hy
    · exact hy
    · rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hy
      obtain ⟨c, hc⟩ := hy
      split_ifs at hc with hex
      · exact False.elim hc
      · exact ofSimplex_mem_of_lt (Quotient.out c).property hc (Nat.lt_succ_of_le hkm)

/-- Every `d`-simplex in `minSubStep p n` with `n < d` is degenerate in `E`. -/
private lemma mem_degenerate_of_mem_minSubStep_of_lt {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    {n d : ℕ} (hnd : n < d) {y : E _⦋d⦌} (hy : y ∈ (minSubStep p n).obj (op ⦋d⦌)) :
    y ∈ E.degenerate d := by
  induction n with
  | zero =>
    dsimp only [minSubStep] at hy
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hy
    obtain ⟨c, hc⟩ := hy
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hc
    obtain ⟨θ, rfl⟩ := hc
    have : Epi θ := (SimplexCategory.epi_iff_surjective (f := θ)).2 fun i ↦
      ⟨0, Fin.ext (by
        have h1 := ((SimplexCategory.Hom.toOrderHom θ) 0).isLt
        have h2 := i.isLt
        simp only [SimplexCategory.len_mk] at h1 h2
        omega)⟩
    exact (E.mem_degenerate_iff _).2 ⟨0, hnd, θ, this, Quotient.out c, rfl⟩
  | succ m ih =>
    dsimp only [minSubStep] at hy
    rcases hy with hy | hy
    · exact ih (Nat.lt_of_succ_lt hnd) hy
    · rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hy
      obtain ⟨c, hc⟩ := hy
      split_ifs at hc with hex
      · exact False.elim hc
      · rw [Subcomplex.mem_ofSimplex_obj_iff] at hc
        obtain ⟨θ, rfl⟩ := hc
        have hfac := image.fac θ
        let r := (image θ).len
        have hr_le : r ≤ m + 1 := by
          have hinj := (SimplexCategory.mono_iff_injective (f := image.ι θ)).1 inferInstance
          have hcard := Fintype.card_le_of_injective _ hinj
          simp only [Fintype.card_fin] at hcard
          omega
        have hrd : r < d := lt_of_le_of_lt hr_le hnd
        refine (E.mem_degenerate_iff _).2
          ⟨r, hrd, factorThruImage θ, inferInstance, E.map (image.ι θ).op (Quotient.out c).val, ?_⟩
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hfac]

/-- **Existence of Minimal Subfibrations**: every Kan fibration `p : E ⟶ B` contains a minimal
subfibration `M ⊆ E` that is a fiberwise strong deformation retract of `E` over `B`. -/
theorem exists_minimalSubfibration {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    ∃ (M : E.Subcomplex) (r : E ⟶ (M : SSet.{u})) (H : E ⊗ Δ[1] ⟶ E),
      IsMinimalFibration (M.ι ≫ p) ∧
      M.ι ≫ r = 𝟙 (M : SSet.{u}) ∧
      r ≫ M.ι ≫ p = p ∧
      ι₀ ≫ H = 𝟙 E ∧
      ι₁ ≫ H = r ≫ M.ι ∧
      M.ι ▷ Δ[1] ≫ H = fst (M : SSet.{u}) Δ[1] ≫ M.ι ∧
      H ≫ p = fst E Δ[1] ≫ p := by
  let M : E.Subcomplex := ⨆ n : ℕ, minSubStep p n
  have hM_obj : ∀ n : ℕ, M.obj (op ⦋n⦌) = (minSubStep p n).obj (op ⦋n⦌) := by
    intro n
    apply Set.Subset.antisymm
    · intro x hx
      rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
      obtain ⟨k, hk⟩ := hx
      rcases le_total k n with hkn | hnk
      · exact minSubStep_mono p hkn (op ⦋n⦌) hk
      · rw [← minSubStep_eq_of_le p hnk]; exact hk
    · intro x hx
      rw [Subfunctor.iSup_obj, Set.mem_iUnion]
      exact ⟨n, hx⟩
  -- Key property of `M`: every `x : E _⦋n⦌` whose boundary lies in `M` is fiberwise rel-boundary
  -- homotopic to a unique `x' ∈ M _⦋n⦌`.
  have hM_exists : ∀ {n : ℕ} (x : E _⦋n⦌),
      Subcomplex.range (∂Δ[n].ι ≫ yonedaEquiv.symm x) ≤ M →
      ∃ y ∈ M.obj (op ⦋n⦌),
        FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm x) (yonedaEquiv.symm y) := by
    intro n x hx
    obtain _ | k := n
    · let r : Setoid (E _⦋0⦌) :=
        { r := fun a b ↦ FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm a) (yonedaEquiv.symm b)
          iseqv := ⟨fun _ ↦ .refl p _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }
      let c : Quotient r := Quotient.mk r x
      refine ⟨Quotient.out c, ?_, ?_⟩
      · rw [hM_obj 0]
        change Quotient.out c ∈ (⨆ c', Subcomplex.ofSimplex (Quotient.out c')).obj (op ⦋0⦌)
        rw [Subfunctor.iSup_obj, Set.mem_iUnion]
        exact ⟨c, Subcomplex.mem_ofSimplex_obj _⟩
      · exact (Quotient.exact (Quotient.out_eq c)).symm
    · have hx_prev : Subcomplex.range (∂Δ[k + 1].ι ≫ yonedaEquiv.symm x) ≤ minSubStep p k := by
        rintro m _ ⟨⟨u, hu⟩, rfl⟩
        -- Since `u ∈ ∂Δ[k + 1].obj m`, its nondegenerate part has dimension `≤ k`.
        have hmemM : (yonedaEquiv.symm x).app m u ∈ M.obj m := hx m ⟨⟨u, hu⟩, rfl⟩
        induction m using Opposite.rec with | op d =>
        induction d using SimplexCategory.rec with | _ r =>
        obtain ⟨d₀, s, _, ⟨u₀, hu₀nd⟩, hu_eq⟩ := (∂Δ[k + 1] : SSet.{u}).exists_nonDegenerate ⟨u, hu⟩
        have hd₀ : d₀ ≤ k := by
          by_contra hgt
          have hge : k + 1 ≤ d₀ := by omega
          have hmono : Mono (stdSimplex.objEquiv u₀.val) :=
            (stdSimplex.mem_nonDegenerate_iff_mono u₀.val).1 (by
              intro hdeg
              exact hu₀nd ((Subcomplex.mem_degenerate_iff _ _).2 hdeg))
          have hinj : Function.Injective (stdSimplex.asOrderHom u₀.val) :=
            (SimplexCategory.mono_iff_injective (f := stdSimplex.objEquiv u₀.val)).1 hmono
          have hcard := Fintype.card_le_of_injective _ hinj
          simp only [Fintype.card_fin] at hcard
          have hdeq : d₀ = k + 1 := by omega
          subst hdeq
          exact u₀.property (Finite.injective_iff_surjective.1 hinj)
        have hu_map : u = (Δ[k + 1] : SSet.{u}).map s.op u₀.val := congrArg Subtype.val hu_eq
        have hv : (yonedaEquiv.symm x).app (op ⦋d₀⦌) u₀.val ∈ (minSubStep p k).obj (op ⦋d₀⦌) := by
          have hvM : (yonedaEquiv.symm x).app (op ⦋d₀⦌) u₀.val ∈ M.obj (op ⦋d₀⦌) :=
            hx (op ⦋d₀⦌) ⟨u₀, rfl⟩
          rw [hM_obj d₀] at hvM
          exact minSubStep_mono p hd₀ (op ⦋d₀⦌) hvM
        change (yonedaEquiv.symm x).app (op ⦋r⦌) u ∈ (minSubStep p k).obj (op ⦋r⦌)
        rw [hu_map, NatTrans.naturality_apply (yonedaEquiv.symm x) s.op u₀.val]
        exact (minSubStep p k).map s.op hv
      let C := { z : E _⦋k + 1⦌ // Subcomplex.range (∂Δ[k + 1].ι ≫ yonedaEquiv.symm z) ≤
        minSubStep p k }
      let r : Setoid C :=
        { r := fun a b ↦
            FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm a.val) (yonedaEquiv.symm b.val)
          iseqv := ⟨fun _ ↦ .refl p _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }
      let xC : C := ⟨x, hx_prev⟩
      let c : Quotient r := Quotient.mk r xC
      have hxout : r.r xC (Quotient.out c) := (Quotient.exact (Quotient.out_eq c)).symm
      by_cases hex : ∃ y : C, r.r y (Quotient.out c) ∧ y.val ∈ (minSubStep p k).obj (op ⦋k + 1⦌)
      · obtain ⟨y, hyr, hyM⟩ := hex
        refine ⟨y.val, ?_, hxout.trans hyr.symm⟩
        rw [hM_obj (k + 1)]
        exact minSubStep_mono p (Nat.le_succ k) (op ⦋k + 1⦌) hyM
      · refine ⟨(Quotient.out c).val, ?_, hxout⟩
        rw [hM_obj (k + 1)]
        right
        rw [Subfunctor.iSup_obj, Set.mem_iUnion]
        refine ⟨c, ?_⟩
        rw [@minimal_ite_false_of _ _ (Classical.propDecidable _) _ _ hex]
        exact Subcomplex.mem_ofSimplex_obj _
  have hM_uniq : ∀ {n : ℕ} {x y : E _⦋n⦌}, x ∈ M.obj (op ⦋n⦌) → y ∈ M.obj (op ⦋n⦌) →
      FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm x) (yonedaEquiv.symm y) → x = y := by
    intro n x y hx hy hxy
    rw [hM_obj n] at hx hy
    obtain _ | k := n
    · let r : Setoid (E _⦋0⦌) :=
        { r := fun a b ↦ FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm a) (yonedaEquiv.symm b)
          iseqv := ⟨fun _ ↦ .refl p _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }
      dsimp only [minSubStep] at hx hy
      rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx hy
      obtain ⟨cx, hcx⟩ := hx
      obtain ⟨cy, hcy⟩ := hy
      have hx_eq : x = Quotient.out cx := by
        rw [Subcomplex.mem_ofSimplex_obj_iff] at hcx
        obtain ⟨θ, rfl⟩ := hcx
        have hθ : θ.op = 𝟙 (op ⦋0⦌) := by rw [Subsingleton.elim θ (𝟙 ⦋0⦌)]; rfl
        rw [hθ, CategoryTheory.Functor.map_id]; rfl
      have hy_eq : y = Quotient.out cy := by
        rw [Subcomplex.mem_ofSimplex_obj_iff] at hcy
        obtain ⟨θ, rfl⟩ := hcy
        have hθ : θ.op = 𝟙 (op ⦋0⦌) := by rw [Subsingleton.elim θ (𝟙 ⦋0⦌)]; rfl
        rw [hθ, CategoryTheory.Functor.map_id]; rfl
      rw [hx_eq, hy_eq] at hxy ⊢
      have hc : cx = cy := by
        rw [← Quotient.out_eq cx, ← Quotient.out_eq cy]
        exact Quotient.sound hxy
      rw [hc]
    · let Mprev := minSubStep p k
      let C := { z : E _⦋k + 1⦌ // Subcomplex.range (∂Δ[k + 1].ι ≫ yonedaEquiv.symm z) ≤ Mprev }
      let r : Setoid C :=
        { r := fun a b ↦
            FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm a.val) (yonedaEquiv.symm b.val)
          iseqv := ⟨fun _ ↦ .refl p _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }
      have hmem_case : ∀ {z : E _⦋k + 1⦌}, z ∈ (minSubStep p (k + 1)).obj (op ⦋k + 1⦌) →
          z ∈ Mprev.obj (op ⦋k + 1⦌) ∨
            ∃ c : Quotient r,
              ¬ (∃ w : C, r.r w (Quotient.out c) ∧ w.val ∈ Mprev.obj (op ⦋k + 1⦌)) ∧
              z = (Quotient.out c).val := by
        intro z hz
        dsimp only [minSubStep] at hz
        rcases hz with hz | hz
        · exact Or.inl hz
        · rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hz
          obtain ⟨c, hc⟩ := hz
          by_cases hex : ∃ w : C, r.r w (Quotient.out c) ∧ w.val ∈ Mprev.obj (op ⦋k + 1⦌)
          · have hex' : ∃ y : { z : E _⦋k + 1⦌ //
                  Subcomplex.range (∂Δ[k + 1].ι ≫ yonedaEquiv.symm z) ≤ minSubStep p k },
                FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm y.val)
                  (yonedaEquiv.symm (Quotient.out c).val) ∧
                y.val ∈ (minSubStep p k).obj (op ⦋k + 1⦌) := hex
            rw [@minimal_ite_true_of _ _ (Classical.propDecidable _) _ _ hex'] at hc
            exact False.elim hc
          · have hex' : ¬ ∃ y : { z : E _⦋k + 1⦌ //
                  Subcomplex.range (∂Δ[k + 1].ι ≫ yonedaEquiv.symm z) ≤ minSubStep p k },
                FiberwiseRelBoundaryHomotopic p (yonedaEquiv.symm y.val)
                  (yonedaEquiv.symm (Quotient.out c).val) ∧
                y.val ∈ (minSubStep p k).obj (op ⦋k + 1⦌) := hex
            rw [@minimal_ite_false_of _ _ (Classical.propDecidable _) _ _ hex'] at hc
            rcases ofSimplex_mem_eq_self_or_mem (Quotient.out c).property hc with rfl | hprev
            · exact Or.inr ⟨c, hex, rfl⟩
            · exact Or.inl hprev
      have hmemC : ∀ {z : E _⦋k + 1⦌}, z ∈ Mprev.obj (op ⦋k + 1⦌) →
          Subcomplex.range (∂Δ[k + 1].ι ≫ yonedaEquiv.symm z) ≤ Mprev := by
        intro z hz
        rintro m _ ⟨⟨u, _⟩, rfl⟩
        have hθ : (yonedaEquiv.symm z).app m u = E.map (stdSimplex.objEquiv u).op z := by
          have := SSet.yonedaEquiv_symm_app_objEquiv_symm z (stdSimplex.objEquiv u)
          simpa using this
        change (yonedaEquiv.symm z).app m u ∈ Mprev.obj m
        rw [hθ]
        exact Mprev.map (stdSimplex.objEquiv u).op hz
      rcases hmem_case hx with hx_prev | ⟨cx, hcx_no, rfl⟩ <;>
      rcases hmem_case hy with hy_prev | ⟨cy, hcy_no, rfl⟩
      · exact eq_of_degenerate_of_boundary_eq
          (mem_degenerate_of_mem_minSubStep_of_lt p (Nat.lt_succ_self k) hx_prev)
          (mem_degenerate_of_mem_minSubStep_of_lt p (Nat.lt_succ_self k) hy_prev)
          ((fiberwiseRelBoundaryHomotopic_iff p _ _).1 hxy).1
      · exact False.elim (hcy_no ⟨⟨x, hmemC hx_prev⟩, hxy, hx_prev⟩)
      · exact False.elim (hcx_no ⟨⟨y, hmemC hy_prev⟩, hxy.symm, hy_prev⟩)
      · have hc : cx = cy := by
          rw [← Quotient.out_eq cx, ← Quotient.out_eq cy]
          exact Quotient.sound hxy
        rw [hc]
  have hMFib : Fibration (M.ι ≫ p) := by
    rw [modelCategoryQuillen.fibration_iff]
    intro X_dom Y_cod g hg
    simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hg
    obtain ⟨n, ⟨i⟩⟩ := hg
    constructor
    intro h b sq
    have sqE : CommSq (h ≫ M.ι) Λ[n + 1, i].ι p b := ⟨by rw [Category.assoc, sq.w]⟩
    have := (modelCategoryQuillen.fibration_iff p).1 inferInstance _
      (modelCategoryQuillen.horn_ι_mem_J (n + 1) i)
    let σ : Δ[n + 1] ⟶ E := sqE.lift
    let τ : Δ[n] ⟶ E := stdSimplex.δ i ≫ σ
    have hτbd : Subcomplex.range (∂Δ[n].ι ≫ τ) ≤ M := by
      rintro m _ ⟨⟨u, hu⟩, rfl⟩
      have hmem : (stdSimplex.δ i).app m u ∈
          (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m := by
        rw [mem_horn_iff]
        intro huniv
        apply hu
        intro a
        have ha : i.succAbove a ∈
            Set.range (stdSimplex.asOrderHom ((stdSimplex.δ i).app m u)) ∪ {i} := by
          rw [huniv]; exact Set.mem_univ _
        rcases ha with ⟨t, ht⟩ | hne
        · exact ⟨t, Fin.succAbove_right_injective ht⟩
        · exact False.elim (Fin.succAbove_ne i a hne)
      have hfac : σ.app m ((stdSimplex.δ i).app m u) =
          (h.app m ⟨(stdSimplex.δ i).app m u, hmem⟩).val :=
        minimal_hom_app_eq sqE.fac_left
          (⟨(stdSimplex.δ i).app m u, hmem⟩ : (Λ[n + 1, i] : SSet.{u}).obj m)
      change σ.app m ((stdSimplex.δ i).app m u) ∈ M.obj m
      rw [hfac]
      exact (h.app m ⟨(stdSimplex.δ i).app m u, hmem⟩).property
    obtain ⟨τ'_x, hτ'_mem, hτ_hom⟩ := hM_exists (yonedaEquiv τ)
      (by simpa [Equiv.symm_apply_apply] using hτbd)
    rw [Equiv.symm_apply_apply, fiberwiseRelBoundaryHomotopic_iff] at hτ_hom
    obtain ⟨hτbd_eq, hτp_eq, K, hK0, hK1, hKrel, hKp⟩ := hτ_hom
    -- Glue constant homotopy on `Λ[n + 1, i]` with `K` on the `i`-th face.
    let A₂ : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, i]
    let A₃ : (Δ[n + 1] : SSet.{u}).Subcomplex := stdSimplex.face ({i}ᶜ : Finset (Fin (n + 2)))
    have hA₂_le : A₂ ≤ ∂Δ[n + 1] := by
      intro m u hu hsurj
      exact hu (by rw [Set.range_eq_univ.2 hsurj, Set.univ_union])
    have hA₃_le : A₃ ≤ ∂Δ[n + 1] := face_singleton_compl_le_boundary i
    have hsup : A₂ ⊔ A₃ = ∂Δ[n + 1] := by
      apply le_antisymm (sup_le hA₂_le hA₃_le)
      intro m u hu
      induction m using Opposite.rec with | op d =>
      induction d using SimplexCategory.rec with | _ r =>
      have hnot : ¬ Function.Surjective (stdSimplex.asOrderHom u) := hu
      simp only [Function.Surjective, not_forall, not_exists] at hnot
      obtain ⟨j, hj⟩ := hnot
      by_cases hji : j = i
      · right
        rw [stdSimplex.mem_face_iff]
        intro t
        simp only [Finset.mem_compl, Finset.mem_singleton]
        exact fun hti ↦ hj t (hti.trans hji.symm)
      · left
        rw [mem_horn_iff]
        intro huniv
        have hjmem : j ∈ Set.range (stdSimplex.asOrderHom u) ∪ {i} := by
          rw [huniv]; exact Set.mem_univ _
        rcases hjmem with ⟨t, ht⟩ | heq
        · exact hj t ht
        · exact hji heq
    have hsq_bd : Subcomplex.BicartSq (A₂ ⊓ A₃) A₂ A₃ ∂Δ[n + 1] := ⟨hsup, rfl⟩
    have hpush_bd := hsq_bd.isPushout
    let f₂ : (A₂ : SSet.{u}) ⟶ (ihom Δ[1]).obj E :=
      minimalCurryR (fst (A₂ : SSet.{u}) Δ[1] ≫ A₂.ι ≫ σ)
    let f₃ : (A₃ : SSet.{u}) ⟶ (ihom Δ[1]).obj E :=
      (stdSimplex.faceSingletonComplIso i).inv ≫ minimalCurryR K
    have hcompat_bd :
        Subcomplex.homOfLE hsq_bd.le₁₂ ≫ f₂ = Subcomplex.homOfLE hsq_bd.le₁₃ ≫ f₃ := by
      apply minimalUncurryR_injective
      rw [minimalUncurryR_natural_left, minimalUncurryR_natural_left, minimalUncurryR_curryR,
        minimalUncurryR_natural_left, minimalUncurryR_curryR]
      ext m ⟨⟨u, hu₂, hu₃⟩, s⟩
      let u' : (Δ[n] : SSet.{u}).obj m :=
        (stdSimplex.faceSingletonComplIso i).inv.app m ⟨u, hu₃⟩
      have hu'_eq : (stdSimplex.δ i).app m u' = u := by
        have h1 := minimal_hom_app_eq (stdSimplex.faceSingletonComplIso_hom_ι i) u'
        have h2 := minimal_hom_app_eq (stdSimplex.faceSingletonComplIso i).inv_hom_id ⟨u, hu₃⟩
        have h3 : A₃.ι.app m ((stdSimplex.faceSingletonComplIso i).hom.app m u') = u :=
          congrArg Subtype.val h2
        exact h1.symm.trans h3
      have hu'_bd : u' ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj m := by
        intro hsurj
        apply hu₂
        ext j
        simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        by_cases hji : j = i
        · exact Or.inr hji
        · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hji
          obtain ⟨t, ht⟩ := hsurj a
          left
          refine ⟨t, ?_⟩
          have hu_at := congrArg (fun x ↦ stdSimplex.asOrderHom x t) hu'_eq
          exact hu_at.symm.trans
            (by change i.succAbove (stdSimplex.asOrderHom u' t) = j; rw [ht, ha])
      change σ.app m u = K.app m (u', s)
      have hKrel' := minimal_hom_app_eq hKrel (⟨u', hu'_bd⟩, s)
      change K.app m (u', s) = σ.app m ((stdSimplex.δ i).app m u') at hKrel'
      rw [hKrel', hu'_eq]
    let g_bd_c : (∂Δ[n + 1] : SSet.{u}) ⟶ (ihom Δ[1]).obj E := hpush_bd.desc f₂ f₃ hcompat_bd
    let g_bd : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ E := minimalUncurryR g_bd_c
    have hg_bd0 : ι₀ ≫ g_bd = ∂Δ[n + 1].ι ≫ σ := by
      refine hpush_bd.hom_ext ?_ ?_
      · rw [minimal_comp_ι₀_uncurryR, hpush_bd.inl_desc, minimalUncurryR_curryR,
          ι₀_fst_assoc, Subcomplex.homOfLE_ι_assoc]
      · rw [minimal_comp_ι₀_uncurryR, hpush_bd.inr_desc, minimalUncurryR_natural_left,
          minimalUncurryR_curryR, ← Category.assoc, ι₀_comp, Category.assoc, hK0,
          Subcomplex.homOfLE_ι_assoc]
        dsimp only [τ]
        rw [← stdSimplex.faceSingletonComplIso_hom_ι i, ← Category.assoc, Iso.inv_hom_id_assoc]
    have hg_bdp : g_bd ≫ p = ∂Δ[n + 1].ι ▷ Δ[1] ≫ fst Δ[n + 1] Δ[1] ≫ σ ≫ p := by
      rw [whiskerRight_fst_assoc]
      have hcur :
          g_bd_c ≫ (ihom Δ[1]).map p = ∂Δ[n + 1].ι ≫ σ ≫ p ≫ minimalCurryR (fst B Δ[1]) := by
        refine hpush_bd.hom_ext ?_ ?_
        · rw [hpush_bd.inl_desc_assoc]
          apply minimalUncurryR_injective
          rw [minimalUncurryR_natural_right, minimalUncurryR_curryR,
            minimalUncurryR_natural_left, minimalUncurryR_natural_left,
            minimalUncurryR_natural_left, minimalUncurryR_natural_left, minimalUncurryR_curryR,
            whiskerRight_fst, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
            whiskerRight_fst_assoc, Subcomplex.homOfLE_ι_assoc, Category.assoc, Category.assoc]
        · rw [hpush_bd.inr_desc_assoc]
          apply minimalUncurryR_injective
          rw [minimalUncurryR_natural_right, minimalUncurryR_natural_left, minimalUncurryR_curryR,
            minimalUncurryR_natural_left, minimalUncurryR_natural_left,
            minimalUncurryR_natural_left, minimalUncurryR_natural_left, minimalUncurryR_curryR,
            Category.assoc, hKp, whiskerRight_fst_assoc, whiskerRight_fst,
            whiskerRight_fst_assoc, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
            Subcomplex.homOfLE_ι_assoc]
          dsimp only [τ]
          rw [← stdSimplex.faceSingletonComplIso_hom_ι i]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rfl
      have := congrArg minimalUncurryR hcur
      rwa [minimalUncurryR_natural_right, minimalUncurryR_natural_left,
        minimalUncurryR_natural_left, minimalUncurryR_natural_left, minimalUncurryR_curryR,
        whiskerRight_fst, whiskerRight_fst_assoc, whiskerRight_fst_assoc] at this
    obtain ⟨H_lift, _, hH_bd, hH_p⟩ := exists_lift_unionProd_hornOne p ∂Δ[n + 1] 0 σ g_bd
      (by simpa using hg_bd0) (fst Δ[n + 1] Δ[1] ≫ σ ≫ p)
      (by simp [ι₀_fst_assoc]) hg_bdp
    let σ₁ : Δ[n + 1] ⟶ E := ι₁ ≫ H_lift
    have hσ₁_bd : ∂Δ[n + 1].ι ≫ σ₁ = ι₁ ≫ g_bd := by
      dsimp only [σ₁]
      rw [← Category.assoc, ← ι₁_comp, Category.assoc, hH_bd]
    have hσ₁_horn : Λ[n + 1, i].ι ≫ σ₁ = h ≫ M.ι := by
      have h1 : Subcomplex.homOfLE hsq_bd.le₂₄ ≫ ∂Δ[n + 1].ι ≫ σ₁ = Λ[n + 1, i].ι ≫ σ₁ := by
        rw [Subcomplex.homOfLE_ι_assoc]
      rw [← h1, hσ₁_bd, minimal_comp_ι₁_uncurryR, hpush_bd.inl_desc, minimalUncurryR_curryR,
        ι₁_fst_assoc]
      exact sqE.fac_left
    have hσ₁_bdM : Subcomplex.range (∂Δ[n + 1].ι ≫ σ₁) ≤ M := by
      rw [hσ₁_bd]
      rintro m _ ⟨⟨u, hu⟩, rfl⟩
      have hu_sup : u ∈ (A₂ ⊔ A₃).obj m := hsup.symm ▸ hu
      rcases hu_sup with hu₂ | hu₃
      · have h2 : (ι₁ ≫ g_bd).app m ⟨u, hu⟩ = σ.app m u :=
          minimal_hom_app_eq (by
            rw [minimal_comp_ι₁_uncurryR, hpush_bd.inl_desc, minimalUncurryR_curryR, ι₁_fst_assoc] :
              Subcomplex.homOfLE hsq_bd.le₂₄ ≫ ι₁ ≫ g_bd = A₂.ι ≫ σ) ⟨u, hu₂⟩
        change (ι₁ ≫ g_bd).app m ⟨u, hu⟩ ∈ M.obj m
        rw [h2]
        have hfac : σ.app m u = (h.app m ⟨u, hu₂⟩).val := minimal_hom_app_eq sqE.fac_left ⟨u, hu₂⟩
        rw [hfac]
        exact (h.app m ⟨u, hu₂⟩).property
      · have h3 : (ι₁ ≫ g_bd).app m ⟨u, hu⟩ =
            (yonedaEquiv.symm τ'_x).app m
              ((stdSimplex.faceSingletonComplIso i).inv.app m ⟨u, hu₃⟩) :=
          minimal_hom_app_eq (by
            rw [minimal_comp_ι₁_uncurryR, hpush_bd.inr_desc, minimalUncurryR_natural_left,
              minimalUncurryR_curryR, ← Category.assoc, ι₁_comp, Category.assoc, hK1] :
              Subcomplex.homOfLE hsq_bd.le₃₄ ≫ ι₁ ≫ g_bd =
                (stdSimplex.faceSingletonComplIso i).inv ≫ yonedaEquiv.symm τ'_x) ⟨u, hu₃⟩
        change (ι₁ ≫ g_bd).app m ⟨u, hu⟩ ∈ M.obj m
        rw [h3]
        let u' := (stdSimplex.faceSingletonComplIso i).inv.app m ⟨u, hu₃⟩
        have hθ : (yonedaEquiv.symm τ'_x).app m u' = E.map (stdSimplex.objEquiv u').op τ'_x := by
          simpa using SSet.yonedaEquiv_symm_app_objEquiv_symm τ'_x (stdSimplex.objEquiv u')
        rw [hθ]
        exact M.map (stdSimplex.objEquiv u').op hτ'_mem
    obtain ⟨σ'_x, hσ'_mem, hσ'_hom⟩ := hM_exists (yonedaEquiv σ₁)
      (by simpa [Equiv.symm_apply_apply] using hσ₁_bdM)
    rw [Equiv.symm_apply_apply, fiberwiseRelBoundaryHomotopic_iff] at hσ'_hom
    have hσ'_range : Subcomplex.range (yonedaEquiv.symm σ'_x) ≤ M := by
      rw [Subcomplex.range_eq_ofSimplex]
      exact (Subcomplex.ofSimplex_le_iff _ _).2 (by simpa [Equiv.apply_symm_apply] using hσ'_mem)
    let σ' : Δ[n + 1] ⟶ (M : SSet.{u}) := Subcomplex.lift (yonedaEquiv.symm σ'_x) hσ'_range
    refine ⟨⟨⟨σ', ?_, ?_⟩⟩⟩
    · rw [← cancel_mono M.ι, Category.assoc, Subcomplex.lift_ι]
      have h1 : Λ[n + 1, i].ι ≫ yonedaEquiv.symm σ'_x =
          Subcomplex.homOfLE hsq_bd.le₂₄ ≫ ∂Δ[n + 1].ι ≫ yonedaEquiv.symm σ'_x := by
        rw [Subcomplex.homOfLE_ι_assoc]
      rw [h1, ← hσ'_hom.1, Subcomplex.homOfLE_ι_assoc]
      exact hσ₁_horn
    · rw [← Category.assoc, Subcomplex.lift_ι, ← hσ'_hom.2.1]
      dsimp only [σ₁]
      rw [Category.assoc, hH_p, ι₁_fst_assoc]
      exact sqE.fac_right
  have hMMin : IsMinimalFibration (M.ι ≫ p) :=
    { eq_of_fiberwiseRelBoundaryHomotopic := fun {n σ τ} hhomM ↦ by
        rw [fiberwiseRelBoundaryHomotopic_iff] at hhomM
        obtain ⟨hbd, hp, H, h0, h1, hrel, hHp⟩ := hhomM
        have hhom : FiberwiseRelBoundaryHomotopic p (σ ≫ M.ι) (τ ≫ M.ι) :=
          (fiberwiseRelBoundaryHomotopic_iff p _ _).2
            ⟨by simp [reassoc_of% hbd], by simpa [Category.assoc] using hp, H ≫ M.ι,
              by simp [reassoc_of% h0], by simp [reassoc_of% h1],
              by simp [reassoc_of% hrel], by simpa [Category.assoc] using hHp⟩
        have hx : yonedaEquiv (σ ≫ M.ι) ∈ M.obj (op ⦋n⦌) := (yonedaEquiv σ).property
        have hy : yonedaEquiv (τ ≫ M.ι) ∈ M.obj (op ⦋n⦌) := (yonedaEquiv τ).property
        have heq := hM_uniq hx hy (by simpa [Equiv.symm_apply_apply] using hhom)
        exact (cancel_mono M.ι).1 (yonedaEquiv.injective heq) }
  -- Construct fiberwise strong deformation retraction inductively on `skeletonOfMono M.ι d`.
  let Step (d : ℕ) :=
    { h : (skeletonOfMono M.ι d : SSet.{u}) ⟶ (ihom Δ[1]).obj E //
      ι₀ ≫ minimalUncurryR h = (skeletonOfMono M.ι d).ι ∧
      Subcomplex.range (ι₁ ≫ minimalUncurryR h) ≤ M ∧
      minimalUncurryR h ≫ p = fst _ _ ≫ (skeletonOfMono M.ι d).ι ≫ p }
  have hE0 : M = skeletonOfMono M.ι 0 := by
    rw [skeletonOfMono_zero]
    exact (Subfunctor.range_ι M).symm
  let baseStep : Step 0 :=
    let h0 : (skeletonOfMono M.ι 0 : SSet.{u}) ⟶ (ihom Δ[1]).obj E :=
      (Subcomplex.eqToIso hE0.symm).hom ≫ minimalCurryR (fst (M : SSet.{u}) Δ[1] ≫ M.ι)
    ⟨h0,
      by rw [minimalUncurryR_natural_left, minimalUncurryR_curryR, ← Category.assoc, ι₀_comp,
           Category.assoc, ι₀_fst_assoc]; rfl,
      by rw [minimalUncurryR_natural_left, minimalUncurryR_curryR, ← Category.assoc, ι₁_comp,
           Category.assoc, ι₁_fst_assoc]
         rintro m _ ⟨x, rfl⟩; exact ((Subcomplex.eqToIso hE0.symm).hom.app m x).property,
      by rw [minimalUncurryR_natural_left, minimalUncurryR_curryR, Category.assoc, Category.assoc,
           whiskerRight_fst_assoc]; rfl⟩
  let nextStep : ∀ (d : ℕ) (s : Step d),
      { s' : Step (d + 1) // relativeCellComplexOfMono.r M.ι d ≫ s'.val = s.val } := fun d s ↦ by
    have hcell : ∀ c : relativeCellComplexOfMono.Cell M.ι d,
        ∃ Hc : Δ[d] ⊗ Δ[1] ⟶ E,
          ι₀ ≫ Hc = c.map ∧
          Subcomplex.range (ι₁ ≫ Hc) ≤ M ∧
          ∂Δ[d].ι ▷ Δ[1] ≫ Hc =
            ((c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t M.ι d) ▷ Δ[1]) ≫ minimalUncurryR
                s.val ∧
          Hc ≫ p = fst Δ[d] Δ[1] ≫ c.map ≫ p := by
      intro c
      let gc : (∂Δ[d] : SSet.{u}) ⊗ Δ[1] ⟶ E :=
        ((c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t M.ι d) ▷ Δ[1]) ≫ minimalUncurryR s.val
      have hgc0 : ι₀ ≫ gc = ∂Δ[d].ι ≫ c.map := by
        dsimp only [gc]
        rw [← Category.assoc, ι₀_comp, Category.assoc, s.property.1]
        simp
      have hgcp : gc ≫ p = ∂Δ[d].ι ▷ Δ[1] ≫ fst Δ[d] Δ[1] ≫ c.map ≫ p := by
        dsimp only [gc]
        rw [Category.assoc, s.property.2.2, whiskerRight_fst_assoc, whiskerRight_fst_assoc]
        have ht := c.ι_t_ι_eq_ι_l_b_ι
        simp only [relativeCellComplexOfMono.Cell.ι_b_ι] at ht
        rw [Category.assoc, reassoc_of% ht]
      obtain ⟨Gc, hGc0, hGc_bd, hGcp⟩ := exists_lift_unionProd_hornOne p ∂Δ[d] 0 c.map gc
        (by simpa using hgc0) (fst Δ[d] Δ[1] ≫ c.map ≫ p)
        (by simp [ι₀_fst_assoc]) hgcp
      let τc : Δ[d] ⟶ E := ι₁ ≫ Gc
      have hτc_bd : Subcomplex.range (∂Δ[d].ι ≫ τc) ≤ M := by
        dsimp only [τc]
        rw [← Category.assoc, ← ι₁_comp, Category.assoc, hGc_bd]
        dsimp only [gc]
        rw [← Category.assoc, ι₁_comp, Category.assoc]
        rintro m _ ⟨u, rfl⟩
        exact s.property.2.1 m ⟨_, rfl⟩
      obtain ⟨τc'_x, hτc'_mem, hτc_hom⟩ := hM_exists (yonedaEquiv τc)
        (by simpa [Equiv.symm_apply_apply] using hτc_bd)
      rw [Equiv.symm_apply_apply, fiberwiseRelBoundaryHomotopic_iff] at hτc_hom
      obtain ⟨_, _, Kc, hKc0, hKc1, hKcrel, hKcp⟩ := hτc_hom
      obtain ⟨Hc, hHc0, hHc1, hHcbd, hHcp⟩ :=
        concat_homotopy_rel p Gc Kc hGc0 rfl hGcp hKc0 hKc1 hKcrel hKcp
      refine ⟨Hc, hHc0, ?_, hHcbd.trans hGc_bd, hHcp⟩
      rw [hHc1, Subcomplex.range_eq_ofSimplex]
      exact (Subcomplex.ofSimplex_le_iff _ _).2 (by simpa [Equiv.apply_symm_apply] using hτc'_mem)
    choose Hc hHc0 hHc1 hHcbd hHcp using hcell
    let h_cells : relativeCellComplexOfMono.sigmaStdSimplex M.ι d ⟶ (ihom Δ[1]).obj E :=
      Sigma.desc (fun c ↦ minimalCurryR (Hc c))
    have hcompat : relativeCellComplexOfMono.t M.ι d ≫ s.val =
        relativeCellComplexOfMono.l M.ι d ≫ h_cells := by
      refine Sigma.hom_ext _ _ fun c ↦ ?_
      rw [relativeCellComplexOfMono.Cell.ι_l_assoc, colimit.ι_desc]
      dsimp only [Cofan.mk_pt, Cofan.mk_ι_app]
      apply minimalUncurryR_injective
      rw [minimalUncurryR_natural_left, minimalUncurryR_natural_left,
        minimalUncurryR_natural_left, minimalUncurryR_curryR,
        ← MonoidalCategory.comp_whiskerRight_assoc, ← hHcbd c]
    let hnext : (skeletonOfMono M.ι (d + 1) : SSet.{u}) ⟶ (ihom Δ[1]).obj E :=
      (relativeCellComplexOfMono.isPushout M.ι d).desc s.val h_cells hcompat
    have hnext0 : ι₀ ≫ minimalUncurryR hnext = (skeletonOfMono M.ι (d + 1)).ι := by
      refine (relativeCellComplexOfMono.isPushout M.ι d).hom_ext ?_ ?_
      · rw [minimal_comp_ι₀_uncurryR,
          (relativeCellComplexOfMono.isPushout M.ι d).inl_desc, s.property.1]
        rfl
      · refine Sigma.hom_ext _ _ fun c ↦ ?_
        rw [minimal_comp_ι₀_uncurryR, (relativeCellComplexOfMono.isPushout M.ι d).inr_desc,
          minimal_comp_ι₀_uncurryR, colimit.ι_desc]
        dsimp only [Cofan.mk_pt, Cofan.mk_ι_app]
        rw [minimalUncurryR_curryR, hHc0 c, c.ι_b_ι]
    have hnext1 : Subcomplex.range (ι₁ ≫ minimalUncurryR hnext) ≤ M := by
      rintro m _ ⟨y, rfl⟩
      have hy : y ∈ Set.range ((relativeCellComplexOfMono.r M.ι d).app m) ∪
          Set.range ((relativeCellComplexOfMono.b M.ι d).app m) := by
        rw [relativeCellComplexOfMono.range_r_app_union_range_b_app]; trivial
      rcases hy with ⟨x, rfl⟩ | ⟨z, rfl⟩
      · have h1 := minimal_hom_app_eq (by
          rw [minimal_comp_ι₁_uncurryR, (relativeCellComplexOfMono.isPushout M.ι d).inl_desc] :
            relativeCellComplexOfMono.r M.ι d ≫ ι₁ ≫ minimalUncurryR hnext =
              ι₁ ≫ minimalUncurryR s.val) x
        exact h1 ▸ s.property.2.1 m ⟨x, rfl⟩
      · induction m using Opposite.rec with | op k =>
        induction k using SimplexCategory.rec with | _ r =>
        obtain ⟨c, u, rfl⟩ := relativeCellComplexOfMono.ιSigmaStdSimplex_jointly_surjective z
        have h2 := minimal_hom_app_eq (by
          rw [Category.assoc, minimal_comp_ι₁_uncurryR,
            (relativeCellComplexOfMono.isPushout M.ι d).inr_desc,
            minimal_comp_ι₁_uncurryR, colimit.ι_desc]
          dsimp only [Cofan.mk_pt, Cofan.mk_ι_app]
          rw [minimalUncurryR_curryR] :
            (c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b M.ι d) ≫ ι₁ ≫ minimalUncurryR hnext =
              ι₁ ≫ Hc c) u
        exact h2 ▸ hHc1 c (op ⦋r⦌) ⟨u, rfl⟩
    have hnextp : minimalUncurryR hnext ≫ p = fst _ _ ≫ (skeletonOfMono M.ι (d + 1)).ι ≫ p := by
      have hcur : hnext ≫ (ihom Δ[1]).map p =
          (skeletonOfMono M.ι (d + 1)).ι ≫ p ≫ minimalCurryR (fst B Δ[1]) := by
        refine (relativeCellComplexOfMono.isPushout M.ι d).hom_ext ?_ ?_
        · rw [(relativeCellComplexOfMono.isPushout M.ι d).inl_desc_assoc]
          apply minimalUncurryR_injective
          rw [minimalUncurryR_natural_right, s.property.2.2, minimalUncurryR_natural_left,
            minimalUncurryR_natural_left, minimalUncurryR_natural_left, minimalUncurryR_curryR,
            whiskerRight_fst, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
            Subcomplex.homOfLE_ι_assoc]
        · refine Sigma.hom_ext _ _ fun c ↦ ?_
          rw [(relativeCellComplexOfMono.isPushout M.ι d).inr_desc_assoc, colimit.ι_desc_assoc]
          dsimp only [Cofan.mk_pt, Cofan.mk_ι_app]
          apply minimalUncurryR_injective
          rw [minimalUncurryR_natural_right, minimalUncurryR_curryR, hHcp c,
            minimalUncurryR_natural_left, minimalUncurryR_natural_left,
            minimalUncurryR_natural_left, minimalUncurryR_natural_left, minimalUncurryR_curryR,
            whiskerRight_fst, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
            whiskerRight_fst_assoc, c.ι_b_ι_assoc]
          rfl
      have := congrArg minimalUncurryR hcur
      rwa [minimalUncurryR_natural_right, minimalUncurryR_natural_left,
        minimalUncurryR_natural_left, minimalUncurryR_curryR,
        whiskerRight_fst, whiskerRight_fst_assoc] at this
    exact ⟨⟨hnext, hnext0, hnext1, hnextp⟩,
      (relativeCellComplexOfMono.isPushout M.ι d).inl_desc _ _ _⟩
  let seq : ∀ d : ℕ, Step d := Nat.rec baseStep (fun d s ↦ (nextStep d s).val)
  have hseq_compat : ∀ {a b : ℕ} (hab : a ≤ b),
      Subcomplex.homOfLE ((skeletonOfMono M.ι).monotone hab) ≫ (seq b).val = (seq a).val := by
    intro a b hab
    induction hab with
    | refl => exact Category.id_comp _
    | @step k hak ih =>
      have hsplit : Subcomplex.homOfLE ((skeletonOfMono M.ι).monotone (Nat.le_succ_of_le hak)) =
          Subcomplex.homOfLE ((skeletonOfMono M.ι).monotone hak) ≫
            relativeCellComplexOfMono.r M.ι k := rfl
      rw [hsplit, Category.assoc, (nextStep k (seq k)).property, ih]
  let hTotal : E ⟶ (ihom Δ[1]).obj E :=
    { app := fun m ↦ TypeCat.ofHom fun x ↦
        (seq (m.unop.len + 1)).val.app m ⟨x, by
          induction m using Opposite.rec with | op d =>
          induction d using SimplexCategory.rec with | _ r =>
          rw [skeletonOfMono_obj_eq_top M.ι (Nat.lt_succ_self r)]; trivial⟩
      naturality := fun m k φ ↦ by
        ext x
        let N := max (m.unop.len + 1) (k.unop.len + 1)
        have hmN : m.unop.len + 1 ≤ N := le_max_left _ _
        have hkN : k.unop.len + 1 ≤ N := le_max_right _ _
        have hxm : x ∈ (skeletonOfMono M.ι (m.unop.len + 1)).obj m := by
          induction m using Opposite.rec with | op d =>
          induction d using SimplexCategory.rec with | _ r =>
          rw [skeletonOfMono_obj_eq_top M.ι (Nat.lt_succ_self r)]; trivial
        have hxk : E.map φ x ∈ (skeletonOfMono M.ι (k.unop.len + 1)).obj k := by
          induction k using Opposite.rec with | op d =>
          induction d using SimplexCategory.rec with | _ r =>
          rw [skeletonOfMono_obj_eq_top M.ι (Nat.lt_succ_self r)]; trivial
        have h1 := minimal_hom_app_eq (hseq_compat hmN) ⟨x, hxm⟩
        have h2 := minimal_hom_app_eq (hseq_compat hkN) ⟨E.map φ x, hxk⟩
        have h3 := NatTrans.naturality_apply (seq N).val φ
          ⟨x, (skeletonOfMono M.ι).monotone hmN m hxm⟩
        exact h2.symm.trans (h3.trans (congrArg (((ihom Δ[1]).obj E).map φ) h1)) }
  have hhTotal_res : ∀ d : ℕ, (skeletonOfMono M.ι d).ι ≫ hTotal = (seq d).val := by
    intro d
    ext m ⟨x, hx⟩
    let N := max d (m.unop.len + 1)
    have h1 := minimal_hom_app_eq (hseq_compat (le_max_right d (m.unop.len + 1))) ⟨x, by
      induction m using Opposite.rec with | op k =>
      induction k using SimplexCategory.rec with | _ r =>
      rw [skeletonOfMono_obj_eq_top M.ι (Nat.lt_succ_self r)]; trivial⟩
    have h2 := minimal_hom_app_eq (hseq_compat (le_max_left d (m.unop.len + 1))) ⟨x, hx⟩
    exact h1.symm.trans h2
  let H : E ⊗ Δ[1] ⟶ E := minimalUncurryR hTotal
  have hH_M : M.ι ▷ Δ[1] ≫ H = fst (M : SSet.{u}) Δ[1] ≫ M.ι := by
    dsimp only [H]
    rw [← minimalUncurryR_natural_left]
    have hM0 : M.ι = (Subcomplex.eqToIso hE0).hom ≫ (skeletonOfMono M.ι 0).ι := rfl
    conv_lhs => rw [hM0]
    rw [Category.assoc, hhTotal_res 0]
    change minimalUncurryR ((Subcomplex.eqToIso hE0).hom ≫ (Subcomplex.eqToIso hE0.symm).hom ≫
      minimalCurryR (fst (M : SSet.{u}) Δ[1] ≫ M.ι)) = _
    have hid : (Subcomplex.eqToIso hE0).hom ≫ (Subcomplex.eqToIso hE0.symm).hom = 𝟙 _ := rfl
    rw [← Category.assoc, hid, Category.id_comp, minimalUncurryR_curryR]
  have hH0 : ι₀ ≫ H = 𝟙 E := by
    ext m x
    have hxm : x ∈ (skeletonOfMono M.ι (m.unop.len + 1)).obj m := by
      induction m using Opposite.rec with | op k =>
      induction k using SimplexCategory.rec with | _ r =>
      rw [skeletonOfMono_obj_eq_top M.ι (Nat.lt_succ_self r)]; trivial
    have h1 := minimal_hom_app_eq (by
      rw [minimal_comp_ι₀_uncurryR, hhTotal_res (m.unop.len + 1), (seq (m.unop.len +
          1)).property.1] :
        (skeletonOfMono M.ι (m.unop.len + 1)).ι ≫ ι₀ ≫ H =
          (skeletonOfMono M.ι (m.unop.len + 1)).ι) ⟨x, hxm⟩
    exact h1
  have hH1_range : Subcomplex.range (ι₁ ≫ H) ≤ M := by
    rintro m _ ⟨x, rfl⟩
    have hxm : x ∈ (skeletonOfMono M.ι (m.unop.len + 1)).obj m := by
      induction m using Opposite.rec with | op k =>
      induction k using SimplexCategory.rec with | _ r =>
      rw [skeletonOfMono_obj_eq_top M.ι (Nat.lt_succ_self r)]; trivial
    have h1 := minimal_hom_app_eq (by
      rw [minimal_comp_ι₁_uncurryR, hhTotal_res (m.unop.len + 1)] :
        (skeletonOfMono M.ι (m.unop.len + 1)).ι ≫ ι₁ ≫ H =
          ι₁ ≫ minimalUncurryR (seq (m.unop.len + 1)).val) ⟨x, hxm⟩
    exact h1 ▸ (seq (m.unop.len + 1)).property.2.1 m ⟨⟨x, hxm⟩, rfl⟩
  have hHp : H ≫ p = fst E Δ[1] ≫ p := by
    ext m ⟨x, s⟩
    have hxm : x ∈ (skeletonOfMono M.ι (m.unop.len + 1)).obj m := by
      induction m using Opposite.rec with | op k =>
      induction k using SimplexCategory.rec with | _ r =>
      rw [skeletonOfMono_obj_eq_top M.ι (Nat.lt_succ_self r)]; trivial
    have h1 := minimal_hom_app_eq (by
      rw [← minimalUncurryR_natural_left, hhTotal_res (m.unop.len + 1)] :
        (skeletonOfMono M.ι (m.unop.len + 1)).ι ▷ Δ[1] ≫ H =
          minimalUncurryR (seq (m.unop.len + 1)).val) (⟨x, hxm⟩, s)
    have h2 := minimal_hom_app_eq (seq (m.unop.len + 1)).property.2.2 (⟨x, hxm⟩, s)
    change p.app m (H.app m (x, s)) = p.app m x
    exact (congrArg (p.app m) h1).trans h2
  let r : E ⟶ (M : SSet.{u}) := Subcomplex.lift (ι₁ ≫ H) hH1_range
  refine ⟨M, r, H, hMMin, ?_, ?_, hH0, (Subcomplex.lift_ι _ _).symm, hH_M, hHp⟩
  · rw [← cancel_mono M.ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp,
      ← Category.assoc, ← ι₁_comp, Category.assoc, hH_M, ← Category.assoc, ι₁_fst, Category.id_comp]
  · rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc, hHp, ← Category.assoc,
      ι₁_fst, Category.id_comp]

end Existence

/-! ### 3. Fiberwise homotopy-to-identity is an isomorphism for minimal fibrations -/

section HomotopyIdIso

/-- If `e : M ⟶ M` is bijective in all dimensions `< n`, then postcomposition with `e` is a
bijection on morphisms `∂Δ[n] ⟶ M`. -/
private lemma boundary_unique_lift_of_bijective_lt {M : SSet.{u}} (e : M ⟶ M) (n : ℕ)
    (ih : ∀ k < n, Function.Bijective (e.app (op ⦋k⦌))) (u : (∂Δ[n] : SSet.{u}) ⟶ M) :
    ∃! v : (∂Δ[n] : SSet.{u}) ⟶ M, v ≫ e = u := by
  have himg_lt : ∀ {m : SimplexCategoryᵒᵖ} (x : (Δ[n] : SSet.{u}).obj m),
      x ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj m →
        (image (stdSimplex.objEquiv x)).len < n := by
    intro m x hx
    set φ := stdSimplex.objEquiv x
    have hinj : Function.Injective (image.ι φ).toOrderHom :=
      (SimplexCategory.mono_iff_injective (f := image.ι φ)).1 inferInstance
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard
    by_contra hge
    have heq : (image φ).len = n := by omega
    have hsurj_ι : Function.Surjective (image.ι φ).toOrderHom := by
      have hcard' : Fintype.card (Fin ((image φ).len + 1)) = Fintype.card (Fin (n + 1)) := by
        simp [heq]
      exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard'⟩ |>.2
    have hsurj_e : Function.Surjective (factorThruImage φ).toOrderHom :=
      (SimplexCategory.epi_iff_surjective (f := factorThruImage φ)).1 inferInstance
    apply hx
    have hcomp : (stdSimplex.asOrderHom x : Fin (m.unop.len + 1) → Fin (n + 1)) =
        (image.ι φ).toOrderHom ∘ (factorThruImage φ).toOrderHom := by
      funext a
      have := congrArg (fun g : m.unop ⟶ ⦋n⦌ ↦ g.toOrderHom a) (image.fac φ).symm
      exact this
    rw [hcomp]
    exact hsurj_ι.comp hsurj_e
  have hm_mem : ∀ {m : SimplexCategoryᵒᵖ} (x : (Δ[n] : SSet.{u}).obj m)
      (hx : x ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj m),
      stdSimplex.objEquiv.symm (image.ι (stdSimplex.objEquiv x)) ∈
        (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op (image (stdSimplex.objEquiv x))) := by
    intro m x hx hsurj
    have hlt := himg_lt x hx
    have hcard := Fintype.card_le_of_surjective _ hsurj
    simp only [Fintype.card_fin] at hcard
    omega
  let invApp : ∀ (d : SimplexCategory), d.len < n → M.obj (op d) → M.obj (op d) :=
    fun d hd ↦ (Equiv.ofBijective (e.app (op d)) (ih d.len hd)).symm
  have hinv_right : ∀ (d : SimplexCategory) (hd : d.len < n) (y : M.obj (op d)),
      e.app (op d) (invApp d hd y) = y :=
    fun d hd y ↦ (Equiv.ofBijective (e.app (op d)) (ih d.len hd)).apply_symm_apply y
  have hbd_map_ι : ∀ {m : SimplexCategoryᵒᵖ} (x : (Δ[n] : SSet.{u}).obj m)
      (hx : x ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj m),
      (∂Δ[n] : SSet.{u}).map (factorThruImage (stdSimplex.objEquiv x)).op
        ⟨stdSimplex.objEquiv.symm (image.ι (stdSimplex.objEquiv x)), hm_mem x hx⟩ = ⟨x, hx⟩ := by
    intro m x hx
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    change factorThruImage (stdSimplex.objEquiv x) ≫ image.ι (stdSimplex.objEquiv x) =
      stdSimplex.objEquiv x
    exact image.fac (stdSimplex.objEquiv x)
  let v : (∂Δ[n] : SSet.{u}) ⟶ M :=
    { app := fun m ↦ TypeCat.ofHom fun x ↦
        M.map (factorThruImage (stdSimplex.objEquiv x.val)).op
          (invApp (image (stdSimplex.objEquiv x.val)) (himg_lt x.val x.property)
            (u.app (op (image (stdSimplex.objEquiv x.val)))
              ⟨stdSimplex.objEquiv.symm (image.ι
                  (stdSimplex.objEquiv x.val)), hm_mem x.val x.property⟩))
      naturality := fun m k f ↦ by
        induction m using Opposite.rec with | op m =>
        induction k using Opposite.rec with | op k =>
        ext ⟨x, hx⟩
        let φ := stdSimplex.objEquiv x
        let x' := (Δ[n] : SSet.{u}).map f x
        have hx' : x' ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op k) := ∂Δ[n].map f hx
        let φ' := stdSimplex.objEquiv x'
        have hφ' : φ' = f.unop ≫ φ := rfl
        have he'_surj : Function.Surjective (factorThruImage φ').toOrderHom :=
          (SimplexCategory.epi_iff_surjective (f := factorThruImage φ')).1 inferInstance
        have hm_inj : Function.Injective (image.ι φ).toOrderHom :=
          (SimplexCategory.mono_iff_injective (f := image.ι φ)).1 inferInstance
        let gFun : Fin ((image φ').len + 1) → Fin ((image φ).len + 1) := fun a ↦
          (factorThruImage φ).toOrderHom (f.unop.toOrderHom (Classical.choose (he'_surj a)))
        have hgFun_eq : ∀ a, (image.ι φ).toOrderHom (gFun a) = (image.ι φ').toOrderHom a := by
          intro a
          have ha := Classical.choose_spec (he'_surj a)
          have h1 := congrArg (fun h : k ⟶ ⦋n⦌ ↦ h.toOrderHom (Classical.choose (he'_surj a)))
            ((image.fac φ').trans (hφ'.trans (by rw [← image.fac φ])))
          change (image.ι φ').toOrderHom ((factorThruImage φ').toOrderHom _) =
            (image.ι φ).toOrderHom ((factorThruImage φ).toOrderHom (f.unop.toOrderHom _)) at h1
          rw [ha] at h1
          exact h1.symm
        let g : image φ' ⟶ image φ := SimplexCategory.Hom.mk
          { toFun := gFun
            monotone' := fun a b hab ↦ by
              by_contra hlt
              have hstrict : StrictMono (image.ι φ).toOrderHom :=
                (image.ι φ).toOrderHom.monotone.strictMono_of_injective hm_inj
              have h1 := hstrict (lt_of_not_ge hlt)
              rw [hgFun_eq b, hgFun_eq a] at h1
              exact not_lt_of_ge ((image.ι φ').toOrderHom.monotone hab) h1 }
        have hg_ι : g ≫ image.ι φ = image.ι φ' :=
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hgFun_eq))
        have he'_g : factorThruImage φ' ≫ g = f.unop ≫ factorThruImage φ := by
          rw [← cancel_mono (image.ι φ), Category.assoc, hg_ι, image.fac, hφ',
            Category.assoc, image.fac]
        have hstep : M.map g.op
            (invApp (image φ) (himg_lt x hx)
              (u.app (op (image φ)) ⟨stdSimplex.objEquiv.symm (image.ι φ), hm_mem x hx⟩)) =
            invApp (image φ') (himg_lt x' hx')
              (u.app (op (image φ')) ⟨stdSimplex.objEquiv.symm (image.ι φ'), hm_mem x' hx'⟩) := by
          apply (ih (image φ').len (himg_lt x' hx')).1
          change e.app (op (image φ')) _ = e.app (op (image φ')) _
          rw [hinv_right _ (himg_lt x' hx'), NatTrans.naturality_apply e g.op,
            hinv_right _ (himg_lt x hx), ← NatTrans.naturality_apply u g.op]
          congr 1
          apply Subtype.ext
          apply stdSimplex.objEquiv.injective
          exact hg_ι
        change M.map (factorThruImage φ').op
            (invApp (image φ') (himg_lt x' hx')
              (u.app (op (image φ')) ⟨stdSimplex.objEquiv.symm (image.ι φ'), hm_mem x' hx'⟩)) =
          M.map f (M.map (factorThruImage φ).op
            (invApp (image φ) (himg_lt x hx)
              (u.app (op (image φ)) ⟨stdSimplex.objEquiv.symm (image.ι φ), hm_mem x hx⟩)))
        rw [← hstep, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
          he'_g, op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
        rfl }
  refine ⟨v, ?_, ?_⟩
  · ext m ⟨x, hx⟩
    induction m using Opposite.rec with | op m =>
    change e.app (op m) (M.map (factorThruImage (stdSimplex.objEquiv x)).op
        (invApp (image (stdSimplex.objEquiv x)) (himg_lt x hx)
          (u.app (op (image (stdSimplex.objEquiv x)))
            ⟨stdSimplex.objEquiv.symm (image.ι (stdSimplex.objEquiv x)), hm_mem x hx⟩))) =
      u.app (op m) ⟨x, hx⟩
    rw [NatTrans.naturality_apply e (factorThruImage (stdSimplex.objEquiv x)).op,
      hinv_right _ (himg_lt x hx),
      ← NatTrans.naturality_apply u (factorThruImage (stdSimplex.objEquiv x)).op, hbd_map_ι x hx]
  · intro v' hv'
    ext m ⟨x, hx⟩
    induction m using Opposite.rec with | op m =>
    have hstep : v'.app (op (image (stdSimplex.objEquiv x)))
        ⟨stdSimplex.objEquiv.symm (image.ι (stdSimplex.objEquiv x)), hm_mem x hx⟩ =
        invApp (image (stdSimplex.objEquiv x)) (himg_lt x hx)
          (u.app (op (image (stdSimplex.objEquiv x)))
            ⟨stdSimplex.objEquiv.symm (image.ι (stdSimplex.objEquiv x)), hm_mem x hx⟩) := by
      apply (ih (image (stdSimplex.objEquiv x)).len (himg_lt x hx)).1
      change e.app (op (image (stdSimplex.objEquiv x))) _ =
        e.app (op (image (stdSimplex.objEquiv x))) _
      rw [hinv_right _ (himg_lt x hx)]
      exact minimal_hom_app_eq hv' (m := op (image (stdSimplex.objEquiv x)))
        ⟨stdSimplex.objEquiv.symm (image.ι (stdSimplex.objEquiv x)), hm_mem x hx⟩
    have hnat := NatTrans.naturality_apply v' (factorThruImage (stdSimplex.objEquiv x)).op
      ⟨stdSimplex.objEquiv.symm (image.ι (stdSimplex.objEquiv x)), hm_mem x hx⟩
    rw [hbd_map_ι x hx] at hnat
    exact hnat.trans (congrArg (M.map (factorThruImage (stdSimplex.objEquiv x)).op) hstep)

/-- Any fiberwise endomorphism of a minimal Kan fibration that is fiberwise homotopic to the
identity is an isomorphism. -/
theorem isIso_of_fiberwiseHomotopy_id {M B : SSet.{u}} (p : M ⟶ B) [IsMinimalFibration p]
    (e : M ⟶ M) (H : M ⊗ Δ[1] ⟶ M)
    (he_p : e ≫ p = p)
    (hH0 : ι₀ ≫ H = 𝟙 M)
    (hH1 : ι₁ ≫ H = e)
    (hHp : H ≫ p = fst M Δ[1] ≫ p) :
    IsIso e := by
  have hbij : ∀ n : ℕ, Function.Bijective (e.app (op ⦋n⦌)) := by
    intro n
    induction n using Nat.strong_induction_on with | ind n ih =>
    have hbd_inv := boundary_unique_lift_of_bijective_lt e n ih
    refine ⟨?_, ?_⟩
    · intro x y hxy
      let σ : Δ[n] ⟶ M := yonedaEquiv.symm x
      let τ : Δ[n] ⟶ M := yonedaEquiv.symm y
      have hσe : σ ≫ e = τ ≫ e := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp]
        simpa [σ, τ] using hxy
      have hbd_eq : ∂Δ[n].ι ≫ σ = ∂Δ[n].ι ≫ τ := by
        obtain ⟨_, _, huniq⟩ := hbd_inv (∂Δ[n].ι ≫ σ ≫ e)
        exact (huniq (∂Δ[n].ι ≫ σ) (Category.assoc _ _ _)).trans
          (huniq (∂Δ[n].ι ≫ τ) (by dsimp only; rw [Category.assoc, hσe])).symm
      have hp_eq : σ ≫ p = τ ≫ p := by
        rw [← he_p, ← Category.assoc, hσe, Category.assoc]
      let K₁ : Δ[n] ⊗ Δ[1] ⟶ M := σ ▷ Δ[1] ≫ H
      let K₂ : Δ[n] ⊗ Δ[1] ⟶ M := τ ▷ Δ[1] ≫ H
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      obtain ⟨L, hL0, hL1, hLrel, hLp⟩ := exists_cube_join p ∂Δ[n] 1 K₁ K₂
        (fst Δ[n] Δ[1] ≫ σ ≫ p)
        (by simp [K₁, Category.assoc, hHp, whiskerRight_fst_assoc])
        (by simp [K₂, Category.assoc, hHp, whiskerRight_fst_assoc, hp_eq])
        (by
          dsimp only [K₁, K₂]
          simp only [h10, ↓reduceIte]
          rw [← Category.assoc, ι₁_comp, Category.assoc, hH1,
            ← Category.assoc, ι₁_comp, Category.assoc, hH1, hσe])
        (by
          dsimp only [K₁, K₂]
          rw [← MonoidalCategory.comp_whiskerRight_assoc, hbd_eq,
            MonoidalCategory.comp_whiskerRight_assoc])
      have hL0' : ι₀ ≫ L = σ := by
        rw [hL0]
        dsimp only [K₁]
        simp only [h10, ↓reduceIte]
        rw [← Category.assoc, ι₀_comp, Category.assoc, hH0, Category.comp_id]
      have hL1' : ι₁ ≫ L = τ := by
        rw [hL1]
        dsimp only [K₂]
        simp only [h10, ↓reduceIte]
        rw [← Category.assoc, ι₀_comp, Category.assoc, hH0, Category.comp_id]
      have hLrel' : ∂Δ[n].ι ▷ Δ[1] ≫ L = fst _ _ ≫ ∂Δ[n].ι ≫ σ := by
        rw [hLrel]
        dsimp only [K₁]
        simp only [h10, ↓reduceIte]
        rw [ι₀_comp_assoc, ι₀_comp_assoc, hH0, Category.comp_id]
      have hLp' : L ≫ p = fst _ _ ≫ σ ≫ p := by
        simpa [ι₀_fst_assoc] using hLp
      have hhom : FiberwiseRelBoundaryHomotopic p σ τ :=
        (fiberwiseRelBoundaryHomotopic_iff p σ τ).2 ⟨hbd_eq, hp_eq, L, hL0', hL1', hLrel', hLp'⟩
      have hστ := IsMinimalFibration.eq_of_fiberwiseRelBoundaryHomotopic (p := p) hhom
      exact yonedaEquiv.symm.injective hστ
    · intro y
      let τ : Δ[n] ⟶ M := yonedaEquiv.symm y
      obtain ⟨v, hv, _⟩ := hbd_inv (∂Δ[n].ι ≫ τ)
      let g : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ M := v ▷ Δ[1] ≫ H
      have hg1 : ι₁ ≫ g = ∂Δ[n].ι ≫ τ := by
        dsimp only [g]
        rw [← Category.assoc, ι₁_comp, Category.assoc, hH1, hv]
      have hvp : v ≫ p = ∂Δ[n].ι ≫ τ ≫ p := by
        calc v ≫ p = v ≫ e ≫ p := by rw [he_p]
          _ = (v ≫ e) ≫ p := by rw [Category.assoc]
          _ = ∂Δ[n].ι ≫ τ ≫ p := by rw [hv, Category.assoc]
      have hgp : g ≫ p = ∂Δ[n].ι ▷ Δ[1] ≫ fst Δ[n] Δ[1] ≫ τ ≫ p := by
        dsimp only [g]
        rw [Category.assoc, hHp, whiskerRight_fst_assoc, whiskerRight_fst_assoc, hvp]
      obtain ⟨G, hG1, hGbd, hGp⟩ := exists_lift_unionProd_hornOne p ∂Δ[n] 1 τ g
        (by simpa using hg1) (fst Δ[n] Δ[1] ≫ τ ≫ p) (by simp [ι₁_fst_assoc]) hgp
      have hG1' : ι₁ ≫ G = τ := by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simpa [h10] using hG1
      let σ : Δ[n] ⟶ M := ι₀ ≫ G
      have hσbd : ∂Δ[n].ι ≫ σ = v := by
        dsimp only [σ]
        rw [← Category.assoc, ← ι₀_comp, Category.assoc, hGbd]
        dsimp only [g]
        rw [← Category.assoc, ι₀_comp, Category.assoc, hH0, Category.comp_id]
      have hσp : σ ≫ p = τ ≫ p := by
        dsimp only [σ]
        rw [Category.assoc, hGp, ι₀_fst_assoc]
      let K₁ : Δ[n] ⊗ Δ[1] ⟶ M := σ ▷ Δ[1] ≫ H
      obtain ⟨L, hL0, hL1, hLrel, hLp⟩ := exists_cube_join p ∂Δ[n] 0 K₁ G
        (fst Δ[n] Δ[1] ≫ τ ≫ p)
        (by simp [K₁, Category.assoc, hHp, whiskerRight_fst_assoc, hσp])
        hGp
        (by
          dsimp only [K₁]
          simp only [↓reduceIte]
          rw [← Category.assoc, ι₀_comp, Category.assoc, hH0, Category.comp_id])
        (by
          dsimp only [K₁]
          rw [hGbd, ← MonoidalCategory.comp_whiskerRight_assoc, hσbd])
      have hL0' : ι₀ ≫ L = σ ≫ e := by
        rw [hL0]
        dsimp only [K₁]
        simp only [↓reduceIte]
        rw [← Category.assoc, ι₁_comp, Category.assoc, hH1]
      have hL1' : ι₁ ≫ L = τ := hL1.trans hG1'
      have hLrel' : ∂Δ[n].ι ▷ Δ[1] ≫ L = fst _ _ ≫ ∂Δ[n].ι ≫ σ ≫ e := by
        rw [hLrel]
        dsimp only [K₁]
        simp only [↓reduceIte]
        rw [ι₁_comp_assoc, ι₁_comp_assoc, hH1]
      have hLp' : L ≫ p = fst _ _ ≫ (σ ≫ e) ≫ p := by
        simpa [ι₁_fst_assoc, Category.assoc, he_p, hσp] using hLp
      have hhom : FiberwiseRelBoundaryHomotopic p (σ ≫ e) τ :=
        (fiberwiseRelBoundaryHomotopic_iff p (σ ≫ e) τ).2
          ⟨by rw [← Category.assoc, hσbd, hv], by rw [Category.assoc, he_p, hσp],
           L, hL0', hL1', hLrel', hLp'⟩
      have hστ := IsMinimalFibration.eq_of_fiberwiseRelBoundaryHomotopic (p := p) hhom
      refine ⟨yonedaEquiv σ, ?_⟩
      have := congrArg yonedaEquiv hστ
      rw [yonedaEquiv_comp] at this
      simpa [τ] using this
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  induction m using Opposite.rec with | op d =>
  induction d using SimplexCategory.rec with | _ n =>
  exact (isIso_iff_bijective _).2 (hbij n)

end HomotopyIdIso

/-! ### 4. Triviality of minimal Kan fibrations over `Δ[n]` and fiber isomorphisms -/

section MinimalTrivialization

/-- The projection `F ⊗ B ⟶ B` is a Kan fibration whenever `F` is a Kan complex. -/
lemma fibration_snd_of_kanComplex (F B : SSet.{u}) [KanComplex F] : Fibration (snd F B) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro X Y i hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  constructor
  intro t b sq
  obtain ⟨l₁, hl₁⟩ := KanComplex.hornFilling (t ≫ fst F B)
  refine ⟨⟨⟨lift l₁ b, ?_, lift_snd _ _⟩⟩⟩
  ext : 1
  · rw [Category.assoc, lift_fst, hl₁]
  · rw [Category.assoc, lift_snd, sq.w]

/-- For a minimal Kan fibration `p : M ⟶ B` and a vertex `b : B _⦋0⦌`, the trivial bundle
`fiber p b ⊗ C ⟶ C` is a minimal Kan fibration. -/
lemma isMinimalFibration_snd_fiber {M B : SSet.{u}} (p : M ⟶ B) [IsMinimalFibration p]
    (b : B _⦋0⦌) (C : SSet.{u}) :
    IsMinimalFibration (snd (fiber p b : SSet.{u}) C) :=
  { toFibration := fibration_snd_of_kanComplex (fiber p b : SSet.{u}) C
    eq_of_fiberwiseRelBoundaryHomotopic := fun {n σ τ} hhom ↦ by
      rw [fiberwiseRelBoundaryHomotopic_iff] at hhom
      obtain ⟨hbd, hsnd, H, h0, h1, hrel, _⟩ := hhom
      have hfp : ∀ {Z : SSet.{u}} (f : Z ⟶ (fiber p b : SSet.{u})), f ≫ (fiber p b).ι ≫ p =
          const b := by
        intro Z f
        rw [← Category.assoc]
        exact (range_le_fiber_iff (f ≫ (fiber p b).ι) p b).1
          (by rintro m _ ⟨z, rfl⟩; exact (f.app m z).property)
      have hhomp : FiberwiseRelBoundaryHomotopic p
          (σ ≫ fst _ _ ≫ (fiber p b).ι) (τ ≫ fst _ _ ≫ (fiber p b).ι) :=
        (fiberwiseRelBoundaryHomotopic_iff p _ _).2
          ⟨by simp [reassoc_of% hbd],
           by rw [Category.assoc, Category.assoc, hfp, Category.assoc, Category.assoc, hfp,
                  comp_const, comp_const],
           H ≫ fst _ _ ≫ (fiber p b).ι,
           by simp [reassoc_of% h0], by simp [reassoc_of% h1],
           by simp [reassoc_of% hrel],
           by rw [Category.assoc, Category.assoc, hfp, Category.assoc, Category.assoc, hfp,
                  comp_const, comp_const, comp_const]⟩
      have heq := IsMinimalFibration.eq_of_fiberwiseRelBoundaryHomotopic (p := p) hhomp
      ext : 1
      · rw [← cancel_mono (fiber p b).ι, Category.assoc, Category.assoc]
        exact heq
      · exact hsnd }

/-- Standard contraction `Δ[n] ⊗ Δ[1] ⟶ Δ[n]` from `const 0` at `t = 0` to `𝟙 Δ[n]` at `t = 1`. -/
private noncomputable def stdSimplexContraction (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n] :=
  let cOrd : Fin (n + 1) × Fin 2 →o Fin (n + 1) :=
    { toFun := fun p ↦ if p.2 = 0 then 0 else p.1
      monotone' := by
        rintro ⟨a, e⟩ ⟨a', e'⟩ ⟨ha, he⟩
        have he' : e ≤ e' := he
        fin_cases e <;> fin_cases e'
        · exact le_rfl
        · exact Fin.zero_le _
        · exact False.elim (by exact not_lt_of_ge he' (by decide))
        · exact ha }
  { app := fun _ ↦ TypeCat.ofHom fun z ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      (cOrd.comp
        ((stdSimplex.objEquiv z.1).toOrderHom.prod (stdSimplex.objEquiv z.2).toOrderHom))) }

private lemma ι₀_stdSimplexContraction (n : ℕ) :
    ι₀ ≫ stdSimplexContraction.{u} n = const (stdSimplex.obj₀Equiv.{u}.symm 0) := by
  ext m u
  apply minimal_stdSimplex_ext_asOrderHom
  intro j
  rfl

private lemma ι₁_stdSimplexContraction (n : ℕ) :
    ι₁ ≫ stdSimplexContraction.{u} n = 𝟙 Δ[n] := by
  ext m u
  apply minimal_stdSimplex_ext_asOrderHom
  intro j
  rfl

/-- **Triviality of Minimal Fibrations over `Δ[n]`**: every minimal Kan fibration `p : M ⟶ Δ[n]`
is isomorphic over `Δ[n]` to the product `F ⊗ Δ[n]`, where `F` is the fiber over vertex `0`. -/
theorem minimalFibration_iso_prod_stdSimplex {M : SSet.{u}} {n : ℕ} (p : M ⟶ Δ[n])
    [IsMinimalFibration p] :
    ∃ e : (fiber p (stdSimplex.obj₀Equiv.{u}.symm 0) : SSet.{u}) ⊗ Δ[n] ≅ M,
      e.hom ≫ p = snd _ _ := by
  let v₀ : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.{u}.symm 0
  let F : M.Subcomplex := fiber p v₀
  let C : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n] := stdSimplexContraction n
  have hC0 : ι₀ ≫ C = const v₀ := ι₀_stdSimplexContraction n
  have hC1 : ι₁ ≫ C = 𝟙 Δ[n] := ι₁_stdSimplexContraction n
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hF_p : F.ι ≫ p = const v₀ :=
    (range_le_fiber_iff F.ι p v₀).1 (Subfunctor.range_ι F).le
  have hbot : ∀ {X : SSet.{u}} (f g : ((⊥ : X.Subcomplex) : SSet.{u}) ⟶ M), f = g := by
    intro X f g; ext m ⟨_, h⟩; exact False.elim h
  have hbotB : ∀ {X : SSet.{u}} (f g : ((⊥ : X.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n]), f = g := by
    intro X f g; ext m ⟨⟨_, h⟩, _⟩; exact False.elim h
  have hbotM : ∀ {X : SSet.{u}} (f g : ((⊥ : X.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ M), f = g := by
    intro X f g; ext m ⟨⟨_, h⟩, _⟩; exact False.elim h
  -- Step 1: Lift contraction of `Δ[n]` from `𝟙 M` at `t = 1` to get `H : M ⊗ Δ[1] ⟶ M`.
  let emptyM : ((⊥ : M.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ M :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ False.elim x.1.property
      naturality := fun _ _ _ ↦ by ext x; exact False.elim x.1.property }
  obtain ⟨H, hH1, _, hHp⟩ := exists_lift_unionProd_hornOne p (⊥ : M.Subcomplex) 1 (𝟙 M) emptyM
    (hbot _ _) (p ▷ Δ[1] ≫ C)
    (by
      simp only [h10, ↓reduceIte, Category.id_comp, ← Category.assoc]
      rw [ι₁_comp, Category.assoc, hC1, Category.comp_id])
    (hbotB _ _)
  have hH1' : ι₁ ≫ H = 𝟙 M := by simpa [h10] using hH1
  have hH0_range : Subcomplex.range (ι₀ ≫ H) ≤ F :=
    (range_le_fiber_iff (ι₀ ≫ H) p v₀).2 (by
      rw [Category.assoc, hHp, ← Category.assoc, ι₀_comp, Category.assoc, hC0, comp_const])
  let r : M ⟶ (F : SSet.{u}) := Subcomplex.lift (ι₀ ≫ H) hH0_range
  have hr_ι : r ≫ F.ι = ι₀ ≫ H := Subcomplex.lift_ι _ _
  let φ : M ⟶ (F : SSet.{u}) ⊗ Δ[n] := lift r p
  -- Step 2: Lift contraction of `Δ[n]` from `fst ≫ F.ι` at `t = 0` to get `G`.
  let emptyP : ((⊥ : ((F : SSet.{u}) ⊗ Δ[n]).Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ M :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ False.elim x.1.property
      naturality := fun _ _ _ ↦ by ext x; exact False.elim x.1.property }
  obtain ⟨G, hG0, _, hGp⟩ := exists_lift_unionProd_hornOne p
    (⊥ : ((F : SSet.{u}) ⊗ Δ[n]).Subcomplex) 0 (fst (F : SSet.{u}) Δ[n] ≫ F.ι) emptyP
    (hbot _ _) (snd (F : SSet.{u}) Δ[n] ▷ Δ[1] ≫ C)
    (by
      simp only [↓reduceIte, Category.assoc, hF_p, comp_const]
      rw [← Category.assoc, ι₀_comp, Category.assoc, hC0, comp_const])
    (hbotB _ _)
  have hG0' : ι₀ ≫ G = fst (F : SSet.{u}) Δ[n] ≫ F.ι := by simpa using hG0
  let ψ : (F : SSet.{u}) ⊗ Δ[n] ⟶ M := ι₁ ≫ G
  have hψ_p : ψ ≫ p = snd (F : SSet.{u}) Δ[n] := by
    dsimp only [ψ]
    rw [Category.assoc, hGp, ← Category.assoc, ι₁_comp, Category.assoc, hC1, Category.comp_id]
  -- Step 3: `φ ≫ ψ` is fiberwise homotopic to `𝟙 M` over `p`, hence an isomorphism.
  obtain ⟨L, hL0, hL1, _, hLp⟩ := exists_cube_join p (⊥ : M.Subcomplex) 0 H (φ ▷ Δ[1] ≫ G)
    (p ▷ Δ[1] ≫ C) hHp
    (by
      rw [Category.assoc, hGp, ← MonoidalCategory.comp_whiskerRight_assoc]
      simp [φ])
    (by
      simp only [↓reduceIte]
      rw [← Category.assoc, ι₀_comp, Category.assoc, hG0']
      simp [φ, hr_ι])
    (hbotM _ _)
  have hφψ_iso : IsIso (φ ≫ ψ) := isIso_of_fiberwiseHomotopy_id p (φ ≫ ψ) L
    (by rw [Category.assoc, hψ_p]; simp [φ])
    (by simpa [hH1'] using hL0)
    (by simpa [← Category.assoc, ι₁_comp, ψ] using hL1)
    (by
      simp only [↓reduceIte] at hLp
      rw [hLp, ← Category.assoc (ι₁) (p ▷ Δ[1]) C, ι₁_comp, Category.assoc, hC1, Category.comp_id])
  -- Step 4: `ψ ≫ φ` is fiberwise homotopic to `𝟙 (F ⊗ Δ[n])` over `snd`, hence an isomorphism.
  obtain ⟨L', hL'0, hL'1, _, hL'p⟩ := exists_cube_join p
    (⊥ : ((F : SSet.{u}) ⊗ Δ[n]).Subcomplex) 1 G (ψ ▷ Δ[1] ≫ H)
    (snd (F : SSet.{u}) Δ[n] ▷ Δ[1] ≫ C) hGp
    (by
      rw [Category.assoc, hHp, ← MonoidalCategory.comp_whiskerRight_assoc, hψ_p])
    (by
      simp only [h10, ↓reduceIte]
      rw [← Category.assoc, ι₁_comp, Category.assoc, hH1', Category.comp_id])
    (hbotM _ _)
  have hL'_range : Subcomplex.range L' ≤ F :=
    (range_le_fiber_iff L' p v₀).2 (by
      simp only [h10, ↓reduceIte] at hL'p
      rw [hL'p, ← Category.assoc (ι₀) (snd _ _ ▷ Δ[1]) C, ι₀_comp, Category.assoc,
        hC0, comp_const, comp_const])
  let L'F : ((F : SSet.{u}) ⊗ Δ[n]) ⊗ Δ[1] ⟶ (F : SSet.{u}) := Subcomplex.lift L' hL'_range
  let K' : ((F : SSet.{u}) ⊗ Δ[n]) ⊗ Δ[1] ⟶ (F : SSet.{u}) ⊗ Δ[n] :=
    lift L'F (fst _ _ ≫ snd _ _)
  have hmin_snd : IsMinimalFibration (snd (F : SSet.{u}) Δ[n]) :=
    isMinimalFibration_snd_fiber p v₀ Δ[n]
  have hψφ_iso : IsIso (ψ ≫ φ) := @isIso_of_fiberwiseHomotopy_id _ _ _ hmin_snd (ψ ≫ φ) K'
    (by rw [Category.assoc]; simp [φ, hψ_p])
    (by
      ext : 1
      · rw [Category.assoc, lift_fst, Category.id_comp, ← cancel_mono F.ι, Category.assoc,
          Subcomplex.lift_ι]
        simpa [hG0'] using hL'0
      · simp [K', ι₀_fst_assoc])
    (by
      ext : 1
      · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, ← cancel_mono F.ι,
          Category.assoc, Subcomplex.lift_ι, Category.assoc, hr_ι]
        simpa [← Category.assoc, ι₀_comp] using hL'1
      · simp [K', φ, hψ_p, ι₁_fst_assoc])
    (by simp [K'])
  -- Step 5: Deduce `IsIso ψ` from `IsIso (φ ≫ ψ)` and `IsIso (ψ ≫ φ)`.
  have hψ_iso : IsIso ψ :=
    ⟨φ ≫ inv (ψ ≫ φ),
     by rw [← Category.assoc, IsIso.hom_inv_id],
     by
       have hinv_eq : inv (φ ≫ ψ) ≫ φ = φ ≫ inv (ψ ≫ φ) := by
         calc inv (φ ≫ ψ) ≫ φ
             = (inv (φ ≫ ψ) ≫ φ) ≫ (ψ ≫ φ ≫ inv (ψ ≫ φ)) := by
                 rw [← Category.assoc ψ φ _, IsIso.hom_inv_id, Category.comp_id]
           _ = (inv (φ ≫ ψ) ≫ (φ ≫ ψ)) ≫ φ ≫ inv (ψ ≫ φ) := by simp [Category.assoc]
           _ = φ ≫ inv (ψ ≫ φ) := by rw [IsIso.inv_hom_id, Category.id_comp]
       rw [← hinv_eq, Category.assoc, IsIso.inv_hom_id]⟩
  exact ⟨asIso ψ, hψ_p⟩

private lemma const_comp_eq {X Y Z : SSet.{u}} (g : Y ⟶ Z) (y : Y _⦋0⦌) :
    (const y : X ⟶ Y) ≫ g = const (g.app (op ⦋0⦌) y) := by
  ext m u
  induction m using Opposite.rec with | op m =>
  exact NatTrans.naturality_apply g (m.const ⦋0⦌ 0).op y

/-- Isomorphism between the fiber of a pullback `pullback.snd q g` over `z` and the fiber of `q`
over `g z`. -/
noncomputable def fiberPullbackIso {X Y Z : SSet.{u}} (q : X ⟶ Y) (g : Z ⟶ Y) (z : Z _⦋0⦌) :
    (fiber (pullback.snd q g) z : SSet.{u}) ≅ (fiber q (g.app (op ⦋0⦌) z) : SSet.{u}) :=
  let toHom : (fiber (pullback.snd q g) z : SSet.{u}) ⟶ (fiber q (g.app (op ⦋0⦌) z) : SSet.{u}) :=
    Subcomplex.lift ((fiber (pullback.snd q g) z).ι ≫ pullback.fst q g)
      ((range_le_fiber_iff _ q _).2 (by
        rw [Category.assoc, pullback.condition, ← Category.assoc,
          (range_le_fiber_iff _ (pullback.snd q g) z).1 (Subfunctor.range_ι _).le,
          const_comp_eq]))
  let invHom : (fiber q (g.app (op ⦋0⦌) z) : SSet.{u}) ⟶ (fiber (pullback.snd q g) z : SSet.{u}) :=
    Subcomplex.lift
      (pullback.lift (fiber q (g.app (op ⦋0⦌) z)).ι (const z) (by
        rw [(range_le_fiber_iff _ q _).1 (Subfunctor.range_ι _).le, const_comp_eq]))
      ((range_le_fiber_iff _ (pullback.snd q g) z).2 (by rw [pullback.lift_snd]))
  { hom := toHom
    inv := invHom
    hom_inv_id := by
      rw [← cancel_mono (fiber (pullback.snd q g) z).ι, Category.assoc, Category.id_comp,
        Subcomplex.lift_ι]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Subcomplex.lift_ι]
      · rw [Category.assoc, pullback.lift_snd, comp_const]
        exact ((range_le_fiber_iff _ (pullback.snd q g) z).1 (Subfunctor.range_ι _).le).symm
    inv_hom_id := by
      rw [← cancel_mono (fiber q (g.app (op ⦋0⦌) z)).ι, Category.assoc, Category.id_comp,
        Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, pullback.lift_fst] }

/-- Isomorphism between the fiber of `snd F B : F ⊗ B ⟶ B` over any vertex and `F`. -/
noncomputable def fiberSndIso (F B : SSet.{u}) (b : B _⦋0⦌) :
    (fiber (snd F B) b : SSet.{u}) ≅ F where
  hom := (fiber (snd F B) b).ι ≫ fst F B
  inv := Subcomplex.lift (lift (𝟙 F) (const b))
    ((range_le_fiber_iff _ (snd F B) b).2 (by rw [lift_snd]))
  hom_inv_id := by
    rw [← cancel_mono (fiber (snd F B) b).ι, Category.assoc, Category.id_comp, Subcomplex.lift_ι]
    ext : 1
    · simp
    · rw [Category.assoc, lift_snd, comp_const]
      exact ((range_le_fiber_iff _ (snd F B) b).1 (Subfunctor.range_ι _).le).symm
  inv_hom_id := by rw [← Category.assoc, Subcomplex.lift_ι, lift_fst]

@[simp] lemma fiberSndIso_hom (F B : SSet.{u}) (b : B _⦋0⦌) :
    (fiberSndIso F B b).hom = (fiber (snd F B) b).ι ≫ fst F B := by rfl

/-- An isomorphism over `B` induces an isomorphism on fibers over every vertex `b`. -/
noncomputable def fiberIsoOfIsoOver {X Y B : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}
    (e : X ≅ Y) (he : e.hom ≫ q = p) (b : B _⦋0⦌) :
    (fiber p b : SSet.{u}) ≅ (fiber q b : SSet.{u}) :=
  have he_inv : e.inv ≫ p = q := by rw [← he, Iso.inv_hom_id_assoc]
  { hom := Subcomplex.lift ((fiber p b).ι ≫ e.hom)
      ((range_le_fiber_iff _ q b).2 (by
        rw [Category.assoc, he]
        exact (range_le_fiber_iff _ p b).1 (Subfunctor.range_ι _).le))
    inv := Subcomplex.lift ((fiber q b).ι ≫ e.inv)
      ((range_le_fiber_iff _ p b).2 (by
        rw [Category.assoc, he_inv]
        exact (range_le_fiber_iff _ q b).1 (Subfunctor.range_ι _).le))
    hom_inv_id := by
      rw [← cancel_mono (fiber p b).ι, Category.assoc, Subcomplex.lift_ι,
        ← Category.assoc, Subcomplex.lift_ι, Category.assoc, Iso.hom_inv_id, Category.comp_id,
        Category.id_comp]
    inv_hom_id := by
      rw [← cancel_mono (fiber q b).ι, Category.assoc, Subcomplex.lift_ι,
        ← Category.assoc, Subcomplex.lift_ι, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Category.id_comp] }

/-- Fibers of a minimal Kan fibration over the endpoints of an edge in the base are isomorphic. -/
theorem nonempty_fiber_iso_of_edge {M B : SSet.{u}} (p : M ⟶ B) [IsMinimalFibration p]
    {x₀ x₁ : B _⦋0⦌} (γ : B.Edge x₀ x₁) :
    Nonempty ((fiber p x₀ : SSet.{u}) ≅ (fiber p x₁ : SSet.{u})) := by
  let g : Δ[1] ⟶ B := yonedaEquiv.symm γ.edge
  have hmin_pb : IsMinimalFibration (pullback.snd p g) :=
    IsMinimalFibration.of_isPullback (IsPullback.of_hasPullback p g)
  obtain ⟨e, he⟩ := @minimalFibration_iso_prod_stdSimplex _ 1 (pullback.snd p g) hmin_pb
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.{u}.symm 0
  let v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.{u}.symm 1
  have hv0 : v₀ = stdSimplex.objEquiv.symm (SimplexCategory.δ 1) := by
    apply stdSimplex.objEquiv.injective
    ext j
    fin_cases j
    rfl
  have hv1 : v₁ = stdSimplex.objEquiv.symm (SimplexCategory.δ 0) := by
    apply stdSimplex.objEquiv.injective
    ext j
    fin_cases j
    rfl
  have hg0 : g.app (op ⦋0⦌) v₀ = x₀ := by
    rw [hv0]
    exact (SSet.yonedaEquiv_symm_app_objEquiv_symm γ.edge (SimplexCategory.δ 1)).trans γ.src_eq
  have hg1 : g.app (op ⦋0⦌) v₁ = x₁ := by
    rw [hv1]
    exact (SSet.yonedaEquiv_symm_app_objEquiv_symm γ.edge (SimplexCategory.δ 0)).trans γ.tgt_eq
  let e₀ := (fiberPullbackIso p g v₀).symm ≪≫
    (fiberIsoOfIsoOver e he v₀).symm ≪≫
    fiberSndIso (fiber (pullback.snd p g) v₀ : SSet.{u}) Δ[1] v₀ ≪≫
    (fiberSndIso (fiber (pullback.snd p g) v₀ : SSet.{u}) Δ[1] v₁).symm ≪≫
    fiberIsoOfIsoOver e he v₁ ≪≫
    fiberPullbackIso p g v₁
  rw [hg0, hg1] at e₀
  exact ⟨e₀⟩

/-- Fibers of a minimal Kan fibration over vertices in the same path component of the base are
isomorphic. -/
theorem nonempty_fiber_iso_of_π₀_eq {M B : SSet.{u}} (p : M ⟶ B) [IsMinimalFibration p]
    {x y : B _⦋0⦌} (hxy : π₀.mk x = π₀.mk y) :
    Nonempty ((fiber p x : SSet.{u}) ≅ (fiber p y : SSet.{u})) := by
  have heqv : Relation.EqvGen (π₀Rel (X := B)) x y := (π₀.mk_eq_mk_iff x y).1 hxy
  clear hxy
  induction heqv with
  | rel a b h =>
    obtain ⟨γ⟩ := h
    exact nonempty_fiber_iso_of_edge p γ
  | refl a => exact ⟨Iso.refl _⟩
  | symm a b _ ih => exact ih.map Iso.symm
  | trans a b c _ _ ih₁ ih₂ => exact ⟨ih₁.some ≪≫ ih₂.some⟩

/-- Given a minimal Kan fibration `p : M ⟶ B`, a simplex `σ : Δ[n] ⟶ B`, and an isomorphism of
`F` with the fiber over vertex `0` of `σ`, the pullback `pullback p σ` is isomorphic over `Δ[n]`
to `F ⊗ Δ[n]`. -/
theorem minimalFibration_iso_prod_stdSimplex_of_fiberIso {M B F : SSet.{u}} (p : M ⟶ B)
    [IsMinimalFibration p] {n : ℕ} (σ : Δ[n] ⟶ B)
    (eF : F ≅ (fiber p (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.{u}.symm 0)) : SSet.{u})) :
    ∃ e : F ⊗ Δ[n] ≅ pullback p σ, e.hom ≫ pullback.snd p σ = snd F Δ[n] := by
  have hmin_pb : IsMinimalFibration (pullback.snd p σ) :=
    IsMinimalFibration.of_isPullback (IsPullback.of_hasPullback p σ)
  obtain ⟨e₁, he₁⟩ := @minimalFibration_iso_prod_stdSimplex _ n (pullback.snd p σ) hmin_pb
  let e₂ : F ≅ (fiber (pullback.snd p σ) (stdSimplex.obj₀Equiv.{u}.symm 0) : SSet.{u}) :=
    eF ≪≫ (fiberPullbackIso p σ (stdSimplex.obj₀Equiv.{u}.symm 0)).symm
  refine ⟨(whiskerRightIso e₂ Δ[n]) ≪≫ e₁, ?_⟩
  simp [Category.assoc, he₁]

end MinimalTrivialization

end SSet
