module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquareSing

/-!
# $\Sigma_1(A)$-Elementary Substructures, Skolem Hulls, and Mostowski Collapse

This module develops the strict $\Sigma_1(A)$ model theory over `⟨jensen ρ, A⟩` needed for
Jensen's fine-structural $\Box_\kappa$ construction:

1. `ZFSet.IsSigma1SubA` (Tarski–Vaught strict $\Sigma_1(A)$-substructures) and `ZFSet.IsSigma1EmbA`
   (strict $\Sigma_1(A)$-elementary embeddings).
2. `ZFSet.StrictHullA ρ A X` ($H_1^{\rho, A}(X)$): monotonicity, inclusion, directed-union
   continuity, idempotence, Tarski–Vaught elementarity, pushforward, and exact reflection.
3. Amenability transfer (`ZFSet.isAmenable_of_sigma1EmbA`,
   `ZFSet.isAmenable_of_cofinal_sStage_sep`).
4. Mostowski collapse + Jensen condensation (`ZFSet.exists_jensen_collapse_of_isSigma1SubA`) via
   `jensen_condensation_of_strictSigma1`.
-/

@[expose] public section

universe u

open scoped Cardinal FirstOrder Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

private lemma fin_one_forall {α : Type*} {P : α → Prop} {x : α} (h : P x) :
    ∀ i : Fin 1, P (![x] i) := fun i ↦ by match i with | 0 => exact h

/-- `IsSigma1SubA ρ A H`: `H ⊆ jensen ρ` satisfies strict $\Sigma_1(A)$ Tarski–Vaught into
`⟨jensen ρ, A⟩`. -/
def IsSigma1SubA (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) (H : Set ZFSet.{u}) : Prop :=
  (∀ x ∈ H, x ∈ jensen ρ) ∧
  ∀ (n : ℕ) (φ : Delta0A (n + 1)) (xs : Fin n → ZFSet.{u}),
    (∀ i, xs i ∈ H) →
    (∃ z ∈ jensen ρ, φ.Eval A (Fin.snoc xs z)) →
    ∃ z ∈ H, φ.Eval A (Fin.snoc xs z)

/-- `IsSigma1EmbA ρ0 A0 ρ A π`: `π : jensen ρ0 → jensen ρ` is strict $\Sigma_1(A)$-elementary. -/
def IsSigma1EmbA (ρ0 : Ordinal.{u}) (A0 : Set ZFSet.{u}) (ρ : Ordinal.{u}) (A : Set ZFSet.{u})
    (π : ZFSet.{u} → ZFSet.{u}) : Prop :=
  (∀ x ∈ jensen ρ0, π x ∈ jensen ρ) ∧
  ∀ (n : ℕ) (φ : Delta0A (n + 1)) (xs : Fin n → ZFSet.{u}),
    (∀ i, xs i ∈ jensen ρ0) →
    ((∃ z ∈ jensen ρ0, φ.Eval A0 (Fin.snoc xs z)) ↔
      ∃ z ∈ jensen ρ, φ.Eval A (Fin.snoc (π ∘ xs) z))

@[simp] theorem isSigma1EmbA_id (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) :
    IsSigma1EmbA ρ A ρ A id :=
  ⟨fun _ h ↦ h, fun _ _ _ _ ↦ Iff.rfl⟩

/-- Canonical strict $\Sigma_1(A)$-Skolem hull `StrictHullA ρ A X` (`H_1^{ρ, A}(X)`). -/
def StrictHullA (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) (X : Set ZFSet.{u}) : Set ZFSet.{u} :=
  {y : ZFSet.{u} | y ∈ jensen ρ ∧
    ∃ (n : ℕ) (φ : Delta0A (n + 2)) (xs : Fin n → ZFSet.{u}),
      (∀ i, xs i ∈ X ∧ xs i ∈ jensen ρ) ∧
      ∃ u ∈ jensen ρ, (unifDelta0A.{u} φ).Eval A (Fin.snoc (Fin.snoc xs y) u)}

theorem strictHullA_subset_jensen {ρ : Ordinal.{u}} {A X : Set ZFSet.{u}} {y : ZFSet.{u}}
    (hy : y ∈ StrictHullA ρ A X) : y ∈ jensen ρ := hy.1

theorem strictHullA_mono {ρ : Ordinal.{u}} {A X Y : Set ZFSet.{u}} (hXY : X ⊆ Y) :
    StrictHullA ρ A X ⊆ StrictHullA ρ A Y := by
  rintro y ⟨hyJ, n, φ, xs, hxs, u, hu, hev⟩
  exact ⟨hyJ, n, φ, xs, fun i ↦ ⟨hXY (hxs i).1, (hxs i).2⟩, u, hu, hev⟩

theorem subset_strictHullA {ρ : Ordinal.{u}} {A X : Set ZFSet.{u}} (hρ : 0 < ρ)
    {x : ZFSet.{u}} (hxX : x ∈ X) (hxJ : x ∈ jensen ρ) :
    x ∈ StrictHullA ρ A X := by
  let φ : Delta0A 3 := Delta0A.eq 0 1
  have hex : ∃ y ∈ jensen ρ, ∃ z ∈ jensen ρ, φ.Eval A (Fin.snoc (Fin.snoc ![x] y) z) := by
    refine ⟨x, hxJ, x, hxJ, ?_⟩
    simp only [φ, Delta0A.eval_eq]
    rfl
  obtain ⟨y, ⟨hyJ, u, huJ, hev⟩, _⟩ := unifDelta0A_exists_unique hρ φ hex
  obtain ⟨z, _, hφ⟩ := unifDelta0A_sound φ huJ hev
  have hxy : x = y := by simpa [φ] using hφ
  rw [← hxy] at hyJ hev
  exact ⟨hyJ, 1, φ, ![x], fun i ↦ by match i with | 0 => exact ⟨hxX, hxJ⟩, u, huJ, hev⟩

theorem strictHullA_iUnion_directed {ρ : Ordinal.{u}} {A : Set ZFSet.{u}}
    {ι : Sort*} [Nonempty ι] {S : ι → Set ZFSet.{u}}
    (hdir : ∀ i j : ι, ∃ k : ι, S i ⊆ S k ∧ S j ⊆ S k) :
    StrictHullA ρ A (⋃ i, S i) = ⋃ i, StrictHullA ρ A (S i) := by
  ext y
  constructor
  · rintro ⟨hyJ, n, φ, xs, hxs, u, huJ, hev⟩
    have hex_k : ∀ m (f : Fin m → ZFSet.{u}), (∀ i, f i ∈ ⋃ j, S j) →
        ∃ k : ι, ∀ i, f i ∈ S k := by
      intro m
      induction m with
      | zero =>
        intro _ _
        exact ⟨Classical.arbitrary ι, fun i ↦ Fin.elim0 i⟩
      | succ m ih =>
        intro f hf
        obtain ⟨k₁, hk₁⟩ := ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
        obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp (hf (Fin.last m))
        obtain ⟨k, h1, h2⟩ := hdir k₁ k₂
        refine ⟨k, fun i ↦ ?_⟩
        cases i using Fin.lastCases with
        | last => exact h2 hk₂
        | cast j => exact h1 (hk₁ j)
    obtain ⟨k, hk⟩ := hex_k n xs (fun i ↦ (hxs i).1)
    exact Set.mem_iUnion.mpr ⟨k, hyJ, n, φ, xs, fun i ↦ ⟨hk i, (hxs i).2⟩, u, huJ, hev⟩
  · intro hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    exact strictHullA_mono (Set.subset_iUnion S i) hi

/-- Eliminating a single hull element `a ∈ StrictHullA ρ A Y` from `StrictHullA`. -/
private lemma strictHullA_elim_insert {ρ : Ordinal.{u}} {A Y : Set ZFSet.{u}} (hρ : 0 < ρ)
    {a : ZFSet.{u}} (ha : a ∈ StrictHullA ρ A Y) :
    StrictHullA ρ A (insert a Y) ⊆ StrictHullA ρ A Y := by
  classical
  obtain ⟨haJ, n, φ, xs, hxs, v, hvJ, hφv⟩ := ha
  rintro y ⟨hyJ, m, ψ, ys, hys, u, huJ, hψu⟩
  let S : Finset (Fin m) := Finset.univ.filter (fun j ↦ ys j ≠ a)
  let e : Fin S.card ≃ {j : Fin m // j ∈ S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let k : ℕ := S.card
  let gs : Fin (n + k) → ZFSet.{u} :=
    Fin.addCases xs (fun j : Fin k ↦ ys (e j).val)
  have hgs : ∀ i : Fin (n + k), gs i ∈ Y ∧ gs i ∈ jensen ρ := fun i ↦ by
    refine Fin.addCases (m := n) (n := k) (fun idx ↦ ?_) (fun idx ↦ ?_) i
    · simpa [gs] using hxs idx
    · have hne : ys (e idx).val ≠ a := (Finset.mem_filter.mp (e idx).property).2
      have hY : ys (e idx).val ∈ Y := by
        rcases (hys (e idx).val).1 with hEq | hY
        · exact (hne hEq).elim
        · exact hY
      simpa [gs] using ⟨hY, (hys (e idx).val).2⟩
  let idxG (i : Fin (n + k)) : Fin (n + k + 5) :=
    i.castSucc.castSucc.castSucc.castSucc.castSucc
  let idxY : Fin (n + k + 5) := (Fin.last (n + k)).castSucc.castSucc.castSucc.castSucc
  let idxA' : Fin (n + k + 5) := (Fin.last (n + k + 2)).castSucc.castSucc
  let idxU' : Fin (n + k + 5) := (Fin.last (n + k + 3)).castSucc
  let idxV' : Fin (n + k + 5) := Fin.last (n + k + 4)
  let mapY : Fin m → Fin (n + k + 5) := fun j ↦
    if h : ys j = a then idxA'
    else idxG (Fin.natAdd n (e.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩))
  let cPhi : Delta0A (n + k + 5) :=
    (unifDelta0A.{u} φ).mapVars
      (Fin.snoc (Fin.snoc (fun i : Fin n ↦ idxG (Fin.castAdd k i)) idxA') idxV')
  let cPsi : Delta0A (n + k + 5) :=
    (unifDelta0A.{u} ψ).mapVars (Fin.snoc (Fin.snoc mapY idxY) idxU')
  let w0 : Fin (n + k + 2) := Fin.last (n + k + 1)
  let θ : Delta0A (n + k + 2) :=
    Delta0A.bdEx w0 (Delta0A.bdEx w0.castSucc (Delta0A.bdEx w0.castSucc.castSucc (cPhi.and cPsi)))
  have hθ_iff : ∀ y' w : ZFSet.{u},
      θ.Eval A (Fin.snoc (Fin.snoc gs y') w) ↔
        ∃ a' ∈ w, ∃ u' ∈ w, ∃ v' ∈ w,
          (unifDelta0A.{u} φ).Eval A (Fin.snoc (Fin.snoc xs a') v') ∧
          (unifDelta0A.{u} ψ).Eval A
            (Fin.snoc (Fin.snoc (fun j ↦ if ys j = a then a' else ys j) y') u') := by
    intro y' w
    simp only [θ, Delta0A.eval_bdEx, Delta0A.eval_and, cPhi, cPsi, Delta0A.mapVars_eval]
    refine exists_congr fun a' ↦ and_congr (by simp [w0])
      (exists_congr fun u' ↦ and_congr (by simp [w0])
      (exists_congr fun v' ↦ and_congr (by simp [w0]) ?_))
    have h1 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc gs y') w) a') u') v' ∘
        Fin.snoc (Fin.snoc (fun i : Fin n ↦ idxG (Fin.castAdd k i)) idxA') idxV' =
        Fin.snoc (Fin.snoc xs a') v' := by
      funext idx
      cases idx using Fin.lastCases with
      | last => simp [idxV']
      | cast idx1 =>
        cases idx1 using Fin.lastCases with
        | last => simp [idxA']
        | cast i => simp [idxG, gs]
    have h2 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc gs y') w) a') u') v' ∘
        Fin.snoc (Fin.snoc mapY idxY) idxU' =
        Fin.snoc (Fin.snoc (fun j ↦ if ys j = a then a' else ys j) y') u' := by
      funext idx
      cases idx using Fin.lastCases with
      | last => simp [idxU']
      | cast idx1 =>
        cases idx1 using Fin.lastCases with
        | last => simp [idxY]
        | cast j =>
          simp only [Function.comp_apply, Fin.snoc_castSucc, mapY]
          by_cases hj : ys j = a
          · simp [hj, idxA']
          · simp only [hj, ↓reduceDIte, ↓reduceIte, idxG, Fin.snoc_castSucc, gs, Fin.addCases_right]
            have he := congrArg Subtype.val (e.apply_symm_apply
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
            exact congrArg ys he
    rw [h1, h2]
  have hrc := isRudClosedSet_jensen_of_pos hρ
  let w : ZFSet.{u} := insert a (insert u {v})
  have hwJ : w ∈ jensen ρ := hrc.insert_mem haJ (hrc.insert_mem huJ (hrc.singleton_mem hvJ))
  have hex : ∃ y' ∈ jensen ρ, ∃ w' ∈ jensen ρ, θ.Eval A (Fin.snoc (Fin.snoc gs y') w') := by
    refine ⟨y, hyJ, w, hwJ, (hθ_iff y w).mpr ⟨a, by simp [w], u, by simp [w], v, by simp [w],
      hφv, ?_⟩⟩
    have hysEq : (fun j ↦ if ys j = a then a else ys j) = ys := by
      funext j; by_cases hj : ys j = a <;> simp [hj]
    rwa [hysEq]
  obtain ⟨y₁, ⟨hy₁J, w₁, hw₁J, hev₁⟩, _⟩ := unifDelta0A_exists_unique hρ θ hex
  obtain ⟨w', hw'J, hθ'⟩ := unifDelta0A_sound θ hw₁J hev₁
  obtain ⟨a', ha'w, u', hu'w, v', hv'w, hφ', hψ'⟩ := (hθ_iff y₁ w').mp hθ'
  have hv'J : v' ∈ jensen ρ := (isTransitive_jensen ρ).mem_trans hv'w hw'J
  have hu'J : u' ∈ jensen ρ := (isTransitive_jensen ρ).mem_trans hu'w hw'J
  have ha'_eq : a' = a := unifDelta0A_unique φ hv'J hvJ hφ' hφv
  rw [ha'_eq] at hψ'
  have hysEq : (fun j ↦ if ys j = a then a else ys j) = ys := by
    funext j; by_cases hj : ys j = a <;> simp [hj]
  rw [hysEq] at hψ'
  have hy₁_eq : y₁ = y := unifDelta0A_unique ψ hu'J huJ hψ' hψu
  rw [hy₁_eq] at hy₁J hev₁
  exact ⟨hy₁J, n + k, θ, gs, hgs, w₁, hw₁J, hev₁⟩

/-- **Idempotence of `StrictHullA`**: `H_1^{ρ, A}(H_1^{ρ, A}(X)) = H_1^{ρ, A}(X)`. -/
theorem strictHullA_idem {ρ : Ordinal.{u}} {A X : Set ZFSet.{u}} (hρ : 0 < ρ) :
    StrictHullA ρ A (StrictHullA ρ A X) = StrictHullA ρ A X := by
  apply Set.Subset.antisymm
  · rintro y ⟨hyJ, m, ψ, ys, hys, u, huJ, hψu⟩
    have hstep : ∀ (k : ℕ) (zs : Fin k → ZFSet.{u}),
        (∀ i, zs i ∈ StrictHullA ρ A X) →
        StrictHullA ρ A (X ∪ Set.range zs) ⊆ StrictHullA ρ A X := by
      intro k
      induction k with
      | zero =>
        intro zs _
        have hr : Set.range zs = ∅ := Set.range_eq_empty_iff.mpr inferInstance
        rw [hr, Set.union_empty]
      | succ k ih =>
        intro zs hzs
        have hEq : X ∪ Set.range zs =
            insert (zs 0) (X ∪ Set.range (fun i : Fin k ↦ zs i.succ)) := by
          ext z
          simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff]
          constructor
          · rintro (hz | ⟨i, rfl⟩)
            · exact Or.inr (Or.inl hz)
            · cases i using Fin.cases with
              | zero => exact Or.inl rfl
              | succ j => exact Or.inr (Or.inr ⟨j, rfl⟩)
          · rintro (rfl | hz | ⟨j, rfl⟩)
            · exact Or.inr ⟨0, rfl⟩
            · exact Or.inl hz
            · exact Or.inr ⟨j.succ, rfl⟩
        rw [hEq]
        have h0 : zs 0 ∈ StrictHullA ρ A (X ∪ Set.range (fun i : Fin k ↦ zs i.succ)) :=
          strictHullA_mono Set.subset_union_left (hzs 0)
        exact (strictHullA_elim_insert hρ h0).trans (ih _ fun j ↦ hzs j.succ)
    refine hstep m ys (fun i ↦ (hys i).1) ⟨hyJ, m, ψ, ys, ?_, u, huJ, hψu⟩
    exact fun i ↦ ⟨Or.inr ⟨i, rfl⟩, (hys i).2⟩
  · exact fun x hx ↦ subset_strictHullA hρ hx hx.1

/-- **Tarski–Vaught $\Sigma_1(A)$-Elementarity of `StrictHullA`**. -/
theorem strictHullA_tarskiVaught {ρ : Ordinal.{u}} {A X : Set ZFSet.{u}} (hρ : 0 < ρ) :
    IsSigma1SubA ρ A (StrictHullA ρ A X) := by
  refine ⟨fun _ hx ↦ hx.1, fun n φ xs hxs hex ↦ ?_⟩
  let φ' : Delta0A (n + 2) :=
    (φ.mapVars (Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc) (Fin.last n).castSucc)).and
      (Delta0A.eq (Fin.last n).castSucc (Fin.last (n + 1)))
  obtain ⟨z₀, hz₀J, hφ₀⟩ := hex
  have hex' : ∃ y ∈ jensen ρ, ∃ z ∈ jensen ρ, φ'.Eval A (Fin.snoc (Fin.snoc xs y) z) := by
    refine ⟨z₀, hz₀J, z₀, hz₀J, ?_⟩
    have hcomp : Fin.snoc (Fin.snoc xs z₀) z₀ ∘
        Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc) (Fin.last n).castSucc = Fin.snoc xs z₀ := by
      funext idx
      cases idx using Fin.lastCases <;> simp
    simp only [φ', Delta0A.eval_and, Delta0A.eval_eq, Delta0A.mapVars_eval, hcomp,
      Fin.snoc_castSucc, Fin.snoc_last]
    exact ⟨hφ₀, trivial⟩
  obtain ⟨y, ⟨hyJ, u, huJ, hev⟩, _⟩ := unifDelta0A_exists_unique hρ φ' hex'
  obtain ⟨z, _, hφ'⟩ := unifDelta0A_sound φ' huJ hev
  have hcomp : Fin.snoc (Fin.snoc xs y) z ∘
      Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc) (Fin.last n).castSucc = Fin.snoc xs y := by
    funext idx
    cases idx using Fin.lastCases <;> simp
  simp only [φ', Delta0A.eval_and, Delta0A.mapVars_eval, Delta0A.eval_eq, hcomp,
    Fin.snoc_castSucc, Fin.snoc_last] at hφ'
  have hyH : y ∈ StrictHullA ρ A (StrictHullA ρ A X) :=
    ⟨hyJ, n, φ', xs, fun i ↦ ⟨hxs i, (hxs i).1⟩, u, huJ, hev⟩
  rw [strictHullA_idem hρ] at hyH
  exact ⟨y, hyH, hφ'.1⟩

/-- Every `IsSigma1EmbA` preserves all `Delta0A` formulas. -/
theorem IsSigma1EmbA.eval_delta0 {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {n : ℕ} (φ : Delta0A n) {xs : Fin n → ZFSet.{u}} (hxs : ∀ i, xs i ∈ jensen ρ0) :
    φ.Eval A0 xs ↔ φ.Eval A (π ∘ xs) := by
  let ψ : Delta0A (n + 1) := φ.mapVars Fin.castSucc
  have h0bar : (∅ : ZFSet.{u}) ∈ jensen ρ0 :=
    Ordinal.toZFSet_zero ▸ toZFSet_mem_jensen_iff.mpr
      (Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hρ0).pos
  have h0 : π ∅ ∈ jensen ρ := hπ.1 _ h0bar
  have h1 := hπ.2 n ψ xs hxs
  have hL : (∃ z ∈ jensen ρ0, ψ.Eval A0 (Fin.snoc xs z)) ↔ φ.Eval A0 xs := by
    simp only [ψ, Delta0A.mapVars_eval]
    have hc : ∀ z, Fin.snoc xs z ∘ Fin.castSucc = xs := fun z ↦ by funext i; simp
    simp only [hc]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨∅, h0bar, h⟩⟩
  have hR : (∃ z ∈ jensen ρ, ψ.Eval A (Fin.snoc (π ∘ xs) z)) ↔ φ.Eval A (π ∘ xs) := by
    simp only [ψ, Delta0A.mapVars_eval]
    have hc : ∀ z, Fin.snoc (π ∘ xs) z ∘ Fin.castSucc = π ∘ xs := fun z ↦ by funext i; simp
    simp only [hc]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨π ∅, h0, h⟩⟩
  exact hL.symm.trans (h1.trans hR)

theorem IsSigma1EmbA.inj {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {x y : ZFSet.{u}} (hx : x ∈ jensen ρ0) (hy : y ∈ jensen ρ0) (hxy : π x = π y) : x = y := by
  have h := (hπ.eval_delta0 hρ0 (Delta0A.eq (0 : Fin 2) 1) (xs := ![x, y])
    (fun i ↦ by match i with | 0 => exact hx | 1 => exact hy)).mpr
  exact h (by simpa using hxy)

theorem IsSigma1EmbA.mem_iff {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {x y : ZFSet.{u}} (hx : x ∈ jensen ρ0) (hy : y ∈ jensen ρ0) :
    x ∈ y ↔ π x ∈ π y := by
  simpa using hπ.eval_delta0 hρ0 (Delta0A.mem (0 : Fin 2) 1) (xs := ![x, y])
    (fun i ↦ by match i with | 0 => exact hx | 1 => exact hy)

theorem IsSigma1EmbA.pred_iff {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {x : ZFSet.{u}} (hx : x ∈ jensen ρ0) :
    x ∈ A0 ↔ π x ∈ A := by
  simpa using hπ.eval_delta0 hρ0 (Delta0A.pred (0 : Fin 1)) (xs := ![x]) (fin_one_forall hx)

/-- Unconditional pushforward of `StrictHullA` along any `IsSigma1EmbA`. -/
theorem strictHullA_pushforward {ρ0 ρ : Ordinal.{u}} {A0 A X : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hπ : IsSigma1EmbA ρ0 A0 ρ A π) :
    π '' StrictHullA ρ0 A0 X ⊆ StrictHullA ρ A (π '' X) := by
  rintro _ ⟨y, ⟨hyJ, n, φ, xs, hxs, u, huJ, hev⟩, rfl⟩
  have hxsJ : ∀ i, Fin.snoc (α := fun _ ↦ ZFSet.{u}) xs y i ∈ jensen ρ0 := fun i ↦ by
    cases i using Fin.lastCases with
    | last => simpa using hyJ
    | cast j => simpa using (hxs j).2
  have hpush := (hπ.2 (n + 1) (unifDelta0A.{u} φ) (Fin.snoc xs y) hxsJ).mp ⟨u, huJ, hev⟩
  obtain ⟨u', hu'J, hev'⟩ := hpush
  have hcomp : Fin.snoc (α := fun _ ↦ ZFSet.{u}) (π ∘ Fin.snoc (α := fun _ ↦ ZFSet.{u}) xs y) u' =
      Fin.snoc (α := fun _ ↦ ZFSet.{u}) (Fin.snoc (α := fun _ ↦ ZFSet.{u}) (π ∘ xs) (π y)) u' := by
    funext idx
    cases idx using Fin.lastCases with
    | last => simp
    | cast idx1 =>
      cases idx1 using Fin.lastCases <;> simp
  rw [hcomp] at hev'
  exact ⟨hπ.1 y hyJ, n, φ, π ∘ xs, fun i ↦ ⟨⟨xs i, (hxs i).1, rfl⟩, hπ.1 _ (hxs i).2⟩,
    u', hu'J, hev'⟩

/-- Exact reflection of `StrictHullA` along any `IsSigma1EmbA`. -/
theorem strictHullA_reflect {ρ0 ρ : Ordinal.{u}} {A0 A X : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    (hX : ∀ x ∈ X, x ∈ jensen ρ0) {y : ZFSet.{u}} (hyJ : y ∈ jensen ρ0)
    (hπy : π y ∈ StrictHullA ρ A (π '' X)) :
    y ∈ StrictHullA ρ0 A0 X := by
  obtain ⟨_, n, φ, zs, hzs, u, huJ, hev⟩ := hπy
  choose xs hxsX hxsEq using fun i ↦ (hzs i).1
  have hxsJ : ∀ i, xs i ∈ jensen ρ0 := fun i ↦ hX _ (hxsX i)
  have hcomp : Fin.snoc (α := fun _ ↦ ZFSet.{u}) (Fin.snoc (α := fun _ ↦ ZFSet.{u}) zs (π y)) u =
      Fin.snoc (α := fun _ ↦ ZFSet.{u}) (π ∘ Fin.snoc (α := fun _ ↦ ZFSet.{u}) xs y) u := by
    funext idx
    cases idx using Fin.lastCases with
    | last => simp
    | cast idx1 =>
      cases idx1 using Fin.lastCases with
      | last => simp
      | cast i => simp [hxsEq i]
  rw [hcomp] at hev
  have hsnocJ : ∀ i, Fin.snoc (α := fun _ ↦ ZFSet.{u}) xs y i ∈ jensen ρ0 := fun i ↦ by
    cases i using Fin.lastCases with
    | last => simpa using hyJ
    | cast j => simpa using hxsJ j
  obtain ⟨u0, hu0J, hev0⟩ := (hπ.2 (n + 1) (unifDelta0A.{u} φ) (Fin.snoc xs y) hsnocJ).mpr
    ⟨u, huJ, hev⟩
  exact ⟨hyJ, n, φ, xs, fun i ↦ ⟨hxsX i, hxsJ i⟩, u0, hu0J, hev0⟩

/-- Pullback of amenability along any `IsSigma1EmbA` into an amenable structure. -/
theorem isAmenable_of_sigma1EmbA {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hA0sub : ∀ x ∈ A0, x ∈ jensen ρ0)
    (hA : IsAmenable ρ A) (hπ : IsSigma1EmbA ρ0 A0 ρ A π) :
    IsAmenable ρ0 A0 := by
  refine ⟨hA0sub, fun u hu ↦ ?_⟩
  let φ : Delta0A 2 :=
    (Delta0A.bdAll (1 : Fin 2) ((Delta0A.mem 2 0).and (Delta0A.pred 2))).and
      (Delta0A.bdAll (0 : Fin 2) (Delta0A.imp (Delta0A.pred 2) (Delta0A.mem 2 1)))
  have hEval : ∀ (B : Set ZFSet.{u}) (u₀ v₀ : ZFSet.{u}),
      φ.Eval B (Fin.snoc ![u₀] v₀) ↔ v₀ = u₀.sep (· ∈ B) := by
    intro B u₀ v₀
    simp only [φ, Delta0A.eval_and, Delta0A.eval_bdAll, Delta0A.eval_mem, Delta0A.eval_pred,
      Delta0A.eval_imp]
    constructor
    · rintro ⟨h1, h2⟩
      ext t; simp only [mem_sep]
      exact ⟨fun ht ↦ h1 t ht, fun ⟨htu, htB⟩ ↦ h2 t htu htB⟩
    · rintro rfl
      exact ⟨fun t ht ↦ mem_sep.mp ht, fun t htu htB ↦ mem_sep.mpr ⟨htu, htB⟩⟩
  have hR : ∃ v ∈ jensen ρ, φ.Eval A (Fin.snoc (π ∘ ![u]) v) := by
    refine ⟨(π u).sep (· ∈ A), hA.2 _ (hπ.1 u hu), ?_⟩
    have hc : π ∘ ![u] = ![π u] := funext fun i ↦ by match i with | 0 => rfl
    rw [hc, hEval]
  obtain ⟨v, hvJ, hφv⟩ := (hπ.2 1 φ ![u] (fin_one_forall hu)).mpr hR
  rw [hEval] at hφv
  rwa [← hφv]

/-- General cofinal-stage criterion for amenability of `⟨jensen β', A'⟩`. -/
theorem isAmenable_of_cofinal_sStage_sep {β' : Ordinal.{u}} {A' : Set ZFSet.{u}}
    (hβ' : 0 < β') (hA'sub : ∀ x ∈ A', x ∈ jensen β')
    (hcof : ∀ o < Ordinal.omega0 * β',
      ∃ o' < Ordinal.omega0 * β', o ≤ o' ∧ (sStage o').sep (· ∈ A') ∈ jensen β') :
    IsAmenable β' A' := by
  refine ⟨hA'sub, fun u hu ↦ ?_⟩
  obtain ⟨o, ho, huo⟩ := exists_sStage_of_mem_jensen hβ' hu
  obtain ⟨o', _, hoo', hvJ⟩ := hcof o ho
  have huo' : u ∈ sStage o' := sStage_subset_of_le hoo' huo
  have hEq : u.sep (· ∈ A') = u ∩ (sStage o').sep (· ∈ A') := by
    ext x
    simp only [mem_sep, mem_inter]
    exact ⟨fun ⟨hxu, hxA⟩ ↦ ⟨hxu, (isTransitive_sStage o').mem_trans hxu huo', hxA⟩,
      fun ⟨hxu, _, hxA⟩ ↦ ⟨hxu, hxA⟩⟩
  rw [hEq]
  exact (isRudClosedSet_jensen_of_pos hβ').inter_mem hu hvJ

/-- **Mostowski Collapse + Jensen Condensation for `IsSigma1SubA`**:
Every strict $\Sigma_1(A)$-elementary subset `H ⊆ jensen ρ` (`0 < ρ`) collapses via Mostowski
collapse to a unique `jensen ρ0` (`0 < ρ0 ≤ ρ`) with a strict $\Sigma_1(A)$-elementary
isomorphism `π : ⟨jensen ρ0, A0⟩ → ⟨jensen ρ, A⟩` onto `H`, fixing every transitive `T ⊆ H`
pointwise, and preserving amenability. -/
theorem exists_jensen_collapse_of_isSigma1SubA {ρ : Ordinal.{u}} {A H : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hH : IsSigma1SubA ρ A H) :
    ∃ (ρ0 : Ordinal.{u}) (A0 : Set ZFSet.{u}) (π : ZFSet.{u} → ZFSet.{u}),
      0 < ρ0 ∧ ρ0 ≤ ρ ∧
      (∀ x ∈ A0, x ∈ jensen ρ0) ∧
      IsSigma1EmbA ρ0 A0 ρ A π ∧
      (∀ y : ZFSet.{u}, (∃ x ∈ jensen ρ0, π x = y) ↔ y ∈ H) ∧
      (∀ T : ZFSet.{u}, T.IsTransitive → (∀ t ∈ T, t ∈ H) →
        ∀ t ∈ T, t ∈ jensen ρ0 ∧ π t = t) ∧
      (IsAmenable ρ A → IsAmenable ρ0 A0) := by
  classical
  let Hset : ZFSet.{u} := (jensen ρ).sep (· ∈ H)
  have hmemH : ∀ x : ZFSet.{u}, x ∈ Hset ↔ x ∈ H := fun x ↦ by
    simp only [Hset, mem_sep]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hH.1 x h, h⟩⟩
  let HType : Type (u + 1) := ↥(Hset : ZFClass.{u})
  let r : HType → HType → Prop := Subrel (· ∈ ·) (· ∈ Hset)
  have hwf : WellFounded r :=
    wellFounded_of_rel_imp_mem (f := fun x : HType ↦ x.val) fun _ _ h ↦ h
  have hsmall : Small.{u} HType := ZFSet.small_coe Hset
  have hext : Relation.IsExtensional r := by
    refine Relation.isExtensional_iff.mpr fun a b hab ↦ ?_
    by_contra hne
    have hneq : a.val ≠ b.val := fun h ↦ hne (Subtype.ext h)
    have hdiff : ∃ z ∈ jensen ρ, (z ∈ a.val ∧ z ∉ b.val) ∨ (z ∈ b.val ∧ z ∉ a.val) := by
      by_contra hno
      push Not at hno
      apply hneq
      ext z
      exact ⟨fun hza ↦
          (hno z ((isTransitive_jensen ρ).mem_trans hza (hH.1 _ ((hmemH _).mp a.property)))).1 hza,
        fun hzb ↦
          (hno z ((isTransitive_jensen ρ).mem_trans hzb (hH.1 _ ((hmemH _).mp b.property)))).2 hzb⟩
    let φDiff : Delta0A 3 :=
      ((Delta0A.mem 2 0).and (Delta0A.mem 2 1).not).or
        ((Delta0A.mem 2 1).and (Delta0A.mem 2 0).not)
    have hJ : ∃ z ∈ jensen ρ, φDiff.Eval A (Fin.snoc ![a.val, b.val] z) := by
      obtain ⟨z, hzJ, hz⟩ := hdiff
      exact ⟨z, hzJ, by simpa [φDiff] using hz⟩
    obtain ⟨z, hzH, hz⟩ := hH.2 2 φDiff ![a.val, b.val]
      (fun i ↦ by
        match i with
        | 0 => exact (hmemH _).mp a.property
        | 1 => exact (hmemH _).mp b.property) hJ
    simp only [φDiff, Delta0A.eval_or, Delta0A.eval_and, Delta0A.eval_mem, Delta0A.eval_not] at hz
    have hiff := hab ⟨z, (hmemH z).mpr hzH⟩
    rcases hz with ⟨hza, hzb⟩ | ⟨hzb, hza⟩
    · exact hzb (hiff.mp hza)
    · exact hza (hiff.mpr hzb)
  let M : ZFSet.{u} := @mostowskiCollapseSet.{u, u + 1} HType r hwf hsmall
  have hMtr : M.IsTransitive := @isTransitive_mostowskiCollapseSet HType r hwf hsmall
  let iso := @mostowskiCollapseSetLanguageEquiv.{u, u + 1} HType r hwf hsmall hext
  let π : ZFSet.{u} → ZFSet.{u} := fun x ↦
    if hx : x ∈ M then (iso.symm ⟨x, hx⟩).val else ∅
  let A0 : Set ZFSet.{u} := {x : ZFSet.{u} | x ∈ M ∧ π x ∈ A}
  have hπH : ∀ x ∈ M, π x ∈ H := fun x hx ↦ by
    simp only [π, hx, ↓reduceDIte]
    exact (hmemH _).mp (iso.symm ⟨x, hx⟩).property
  have hπJ : ∀ x ∈ M, π x ∈ jensen ρ := fun x hx ↦ hH.1 _ (hπH x hx)
  have hπ_surj : ∀ y : ZFSet.{u}, (∃ x ∈ M, π x = y) ↔ y ∈ H := by
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hπH x hx
    · intro hy
      let a : HType := ⟨y, (hmemH y).mpr hy⟩
      have hia : (iso a).val ∈ M := (iso a).property
      refine ⟨(iso a).val, hia, ?_⟩
      simp only [π, hia, ↓reduceDIte]
      exact congrArg Subtype.val (iso.symm_apply_apply a)
  have hπ_inj : ∀ x₁ ∈ M, ∀ x₂ ∈ M, π x₁ = π x₂ → x₁ = x₂ := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    simp only [π, hx₁, hx₂, ↓reduceDIte] at heq
    have hsub : iso.symm ⟨x₁, hx₁⟩ = iso.symm ⟨x₂, hx₂⟩ := Subtype.ext heq
    exact congrArg Subtype.val (iso.symm.injective hsub)
  have hπ_mem : ∀ x₁ ∈ M, ∀ x₂ ∈ M, x₁ ∈ x₂ ↔ π x₁ ∈ π x₂ := fun x₁ hx₁ x₂ hx₂ ↦ by
    simp only [π, hx₁, hx₂, ↓reduceDIte]
    have hrel := FirstOrder.Language.StrongHomClass.realize_boundedFormula iso.symm
      (Term.bdMem (α := Empty) (n := 2) (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)))
      (v := Empty.elim) (xs := ![(⟨x₁, hx₁⟩ : (M : ZFClass.{u})), ⟨x₂, hx₂⟩])
    simp only [Term.realize_bdMem, Term.realize, Sum.elim_inr, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hrel
    exact hrel.symm
  have hπ_d0 : ∀ {n : ℕ} (φ : Delta0A n) {xs : Fin n → ZFSet.{u}},
      (∀ i, xs i ∈ M) → (φ.Eval A0 xs ↔ φ.Eval A (π ∘ xs)) := by
    intro n φ
    induction φ with
    | falsum => intro _ _; rfl
    | eq i j =>
      intro xs hxs
      exact ⟨fun h ↦ congrArg π h, fun h ↦ hπ_inj _ (hxs i) _ (hxs j) h⟩
    | mem i j => intro xs hxs; exact hπ_mem _ (hxs i) _ (hxs j)
    | pred i =>
      intro xs hxs
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hxs i, h⟩⟩
    | imp φ₁ φ₂ ih₁ ih₂ => intro xs hxs; exact imp_congr (ih₁ hxs) (ih₂ hxs)
    | @bdAll k b ψ ih =>
      intro xs hxs
      constructor
      · intro h z hzb
        by_contra hnot
        have hzJ : z ∈ jensen ρ := (isTransitive_jensen ρ).mem_trans hzb (hπJ _ (hxs b))
        let θ : Delta0A (k + 1) := (Delta0A.mem (Fin.last k) b.castSucc).and ψ.not
        have hexJ : ∃ z' ∈ jensen ρ, θ.Eval A (Fin.snoc (π ∘ xs) z') := by
          refine ⟨z, hzJ, ?_⟩
          simp only [θ, Delta0A.eval_and, Delta0A.eval_mem, Delta0A.eval_not,
            Fin.snoc_castSucc, Fin.snoc_last]
          exact ⟨hzb, hnot⟩
        obtain ⟨z', hz'H, hθ'⟩ := hH.2 k θ (π ∘ xs) (fun i ↦ hπH _ (hxs i)) hexJ
        obtain ⟨w, hwM, rfl⟩ := (hπ_surj z').mpr hz'H
        simp only [θ, Delta0A.eval_and, Delta0A.eval_mem, Delta0A.eval_not,
          Fin.snoc_castSucc, Fin.snoc_last] at hθ'
        have hwb : w ∈ xs b := (hπ_mem w hwM _ (hxs b)).mpr hθ'.1
        have hsnoc : Fin.snoc (π ∘ xs) (π w) = π ∘ Fin.snoc xs w := by
          funext idx; cases idx using Fin.lastCases <;> simp
        rw [hsnoc] at hθ'
        have hsnocM : ∀ i, Fin.snoc (α := fun _ ↦ ZFSet.{u}) xs w i ∈ M := fun i ↦ by
          cases i using Fin.lastCases with
          | last => simpa using hwM
          | cast j => simpa using hxs j
        exact hθ'.2 ((ih hsnocM).mp (h w hwb))
      · intro h w hwb
        have hwM : w ∈ M := hMtr.mem_trans hwb (hxs b)
        have hsnoc : Fin.snoc (π ∘ xs) (π w) = π ∘ Fin.snoc xs w := by
          funext idx; cases idx using Fin.lastCases <;> simp
        have hsnocM : ∀ i, Fin.snoc (α := fun _ ↦ ZFSet.{u}) xs w i ∈ M := fun i ↦ by
          cases i using Fin.lastCases with
          | last => simpa using hwM
          | cast j => simpa using hxs j
        exact (ih hsnocM).mpr (by rw [← hsnoc]; exact h (π w) ((hπ_mem w hwM _ (hxs b)).mp hwb))
  have hπ_s1 : ∀ {n : ℕ} (φ : Delta0A (n + 1)) {xs : Fin n → ZFSet.{u}},
      (∀ i, xs i ∈ M) →
      ((∃ z ∈ M, φ.Eval A0 (Fin.snoc xs z)) ↔ ∃ z ∈ jensen ρ, φ.Eval A (Fin.snoc (π ∘ xs) z)) := by
    intro n φ xs hxs
    constructor
    · rintro ⟨z, hzM, hφ⟩
      have hsnoc : π ∘ Fin.snoc xs z = Fin.snoc (π ∘ xs) (π z) := by
        funext idx; cases idx using Fin.lastCases <;> simp
      refine ⟨π z, hπJ z hzM, ?_⟩
      rw [← hsnoc]
      exact (hπ_d0 φ fun i ↦ by
        cases i using Fin.lastCases with
        | last => simpa using hzM
        | cast j => simpa using hxs j).mp hφ
    · intro hexJ
      obtain ⟨z', hz'H, hφ'⟩ := hH.2 n φ (π ∘ xs) (fun i ↦ hπH _ (hxs i)) hexJ
      obtain ⟨z, hzM, rfl⟩ := (hπ_surj z').mpr hz'H
      have hsnoc : π ∘ Fin.snoc xs z = Fin.snoc (π ∘ xs) (π z) := by
        funext idx; cases idx using Fin.lastCases <;> simp
      rw [← hsnoc] at hφ'
      exact ⟨z, hzM, (hπ_d0 φ fun i ↦ by
        cases i using Fin.lastCases with
        | last => simpa using hzM
        | cast j => simpa using hxs j).mpr hφ'⟩
  have hcond := jensen_condensation_of_strictSigma1 hρ hMtr hπJ (by
    intro k φ xs hcase
    let vals : Fin k → ZFSet.{u} := fun i ↦ (xs i).val
    have hvalsM : ∀ i, vals i ∈ M := fun i ↦ (xs i).property
    let πxs : Fin k → (jensen ρ : ZFClass.{u}) := fun i ↦ ⟨π (xs i).val, hπJ _ (xs i).property⟩
    rcases hcase with hD0 | ⟨ψ, hψD0, rfl⟩ | ⟨ψ, hψD0, rfl⟩
    · rw [← Delta0A.eval_ofIsDelta0 hMtr A0 hD0,
        ← Delta0A.eval_ofIsDelta0 (isTransitive_jensen ρ) A hD0]
      exact hπ_d0 (Delta0A.ofIsDelta0.{u} hD0) hvalsM
    · simp only [BoundedFormula.realize_ex]
      have hL : (∃ z : (M : ZFClass.{u}), ψ.Realize Empty.elim (Fin.snoc xs z)) ↔
          ∃ z ∈ M, (Delta0A.ofIsDelta0.{u} hψD0).Eval A0 (Fin.snoc vals z) := by
        constructor
        · rintro ⟨z, hz⟩
          refine ⟨z.val, z.property, ?_⟩
          have hc : (fun i ↦ (Fin.snoc (α := fun _ ↦ (M : ZFClass.{u})) xs z i).val) =
              Fin.snoc vals z.val := by
            funext i; cases i using Fin.lastCases <;> simp [vals]
          rw [← hc]
          exact (Delta0A.eval_ofIsDelta0 hMtr A0 hψD0 (Fin.snoc xs z)).mpr hz
        · rintro ⟨z, hzM, hz⟩
          let zM : (M : ZFClass.{u}) := ⟨z, hzM⟩
          refine ⟨zM, (Delta0A.eval_ofIsDelta0 hMtr A0 hψD0 (Fin.snoc xs zM)).mp ?_⟩
          have hc : (fun i ↦ (Fin.snoc (α := fun _ ↦ (M : ZFClass.{u})) xs zM i).val) =
              Fin.snoc vals z := by
            funext i; cases i using Fin.lastCases <;> simp [vals, zM]
          rwa [hc]
      have hR : (∃ z : (jensen ρ : ZFClass.{u}), ψ.Realize Empty.elim (Fin.snoc πxs z)) ↔
          ∃ z ∈ jensen ρ, (Delta0A.ofIsDelta0.{u} hψD0).Eval A (Fin.snoc (π ∘ vals) z) := by
        constructor
        · rintro ⟨z, hz⟩
          refine ⟨z.val, z.property, ?_⟩
          have hc : (fun i ↦ (Fin.snoc (α := fun _ ↦ (jensen ρ : ZFClass.{u})) πxs z i).val) =
              Fin.snoc (π ∘ vals) z.val := by
            funext i; cases i using Fin.lastCases <;> simp [πxs, vals]
          rw [← hc]
          exact (Delta0A.eval_ofIsDelta0 (isTransitive_jensen ρ) A hψD0 (Fin.snoc πxs z)).mpr hz
        · rintro ⟨z, hzJ, hz⟩
          let zJ : (jensen ρ : ZFClass.{u}) := ⟨z, hzJ⟩
          refine ⟨zJ,
            (Delta0A.eval_ofIsDelta0 (isTransitive_jensen ρ) A hψD0 (Fin.snoc πxs zJ)).mp ?_⟩
          have hc : (fun i ↦ (Fin.snoc (α := fun _ ↦ (jensen ρ : ZFClass.{u})) πxs zJ i).val) =
              Fin.snoc (π ∘ vals) z := by
            funext i; cases i using Fin.lastCases <;> simp [πxs, vals, zJ]
          rwa [hc]
      exact hL.trans ((hπ_s1 (Delta0A.ofIsDelta0.{u} hψD0) hvalsM).trans hR.symm)
    · let θ2 : Delta0A (k + 1) :=
        Delta0A.bdEx (Fin.last k) (Delta0A.bdEx (Fin.last k).castSucc
          ((Delta0A.ofIsDelta0.{u} hψD0).mapVars
            (Fin.snoc (Fin.snoc (fun i : Fin k ↦ i.castSucc.castSucc.castSucc)
              (Fin.last (k + 1)).castSucc) (Fin.last (k + 2)))))
      have hθ2_eval : ∀ (B : Set ZFSet.{u}) (us : Fin k → ZFSet.{u}) (w : ZFSet.{u}),
          θ2.Eval B (Fin.snoc us w) ↔
            ∃ z₁ ∈ w, ∃ z₂ ∈ w,
              (Delta0A.ofIsDelta0.{u} hψD0).Eval B (Fin.snoc (Fin.snoc us z₁) z₂) := by
        intro B us w
        simp only [θ2, Delta0A.eval_bdEx, Delta0A.mapVars_eval, Fin.snoc_castSucc, Fin.snoc_last]
        refine exists_congr fun z₁ ↦ and_congr Iff.rfl (exists_congr fun z₂ ↦ and_congr Iff.rfl ?_)
        have hc : Fin.snoc (Fin.snoc (Fin.snoc us w) z₁) z₂ ∘
            Fin.snoc (Fin.snoc (fun i : Fin k ↦ i.castSucc.castSucc.castSucc)
              (Fin.last (k + 1)).castSucc) (Fin.last (k + 2)) =
            Fin.snoc (Fin.snoc us z₁) z₂ := by
          funext idx
          cases idx using Fin.lastCases with
          | last => simp
          | cast idx1 => cases idx1 using Fin.lastCases <;> simp
        rw [hc]
      have hL : (∃ z₁ : (M : ZFClass.{u}), ∃ z₂ : (M : ZFClass.{u}),
            ψ.Realize Empty.elim (Fin.snoc (Fin.snoc xs z₁) z₂)) ↔
          ∃ w ∈ M, θ2.Eval A0 (Fin.snoc vals w) := by
        constructor
        · rintro ⟨z₁, z₂, hz⟩
          have hwJ : ({π z₁.val, π z₂.val} : ZFSet.{u}) ∈ jensen ρ :=
            (isRudClosedSet_jensen_of_pos hρ).insert_mem (hπJ _ z₁.property)
              ((isRudClosedSet_jensen_of_pos hρ).singleton_mem (hπJ _ z₂.property))
          let φPair : Delta0A 3 := (Delta0A.mem (0 : Fin 2).castSucc (Fin.last 2)).and
            (Delta0A.mem (1 : Fin 2).castSucc (Fin.last 2))
          have hPairJ : ∃ w ∈ jensen ρ, φPair.Eval A (Fin.snoc (π ∘ ![z₁.val, z₂.val]) w) := by
            refine ⟨{π z₁.val, π z₂.val}, hwJ, ?_⟩
            simp only [φPair, Delta0A.eval_and, Delta0A.eval_mem, Fin.snoc_castSucc, Fin.snoc_last]
            exact ⟨by simp, by simp⟩
          obtain ⟨w, hwM, hPairM⟩ := (hπ_s1 φPair (xs := ![z₁.val, z₂.val])
            (fun i ↦ by match i with | 0 => exact z₁.property | 1 => exact z₂.property)).mpr hPairJ
          simp only [φPair, Delta0A.eval_and, Delta0A.eval_mem, Fin.snoc_castSucc,
            Fin.snoc_last] at hPairM
          refine ⟨w, hwM, (hθ2_eval A0 vals w).mpr ⟨z₁.val, hPairM.1, z₂.val, hPairM.2, ?_⟩⟩
          have hc : (fun i ↦ (Fin.snoc (α := fun _ ↦ (M : ZFClass.{u}))
              (Fin.snoc (α := fun _ ↦ (M : ZFClass.{u})) xs z₁) z₂ i).val) =
              Fin.snoc (Fin.snoc vals z₁.val) z₂.val := by
            funext idx; cases idx using Fin.lastCases with
            | last => simp
            | cast idx1 => cases idx1 using Fin.lastCases <;> simp [vals]
          rw [← hc]
          exact (Delta0A.eval_ofIsDelta0 hMtr A0 hψD0 _).mpr hz
        · rintro ⟨w, hwM, hw⟩
          obtain ⟨z₁, hz₁w, z₂, hz₂w, hψ⟩ := (hθ2_eval A0 vals w).mp hw
          have hz₁M : z₁ ∈ M := hMtr.mem_trans hz₁w hwM
          have hz₂M : z₂ ∈ M := hMtr.mem_trans hz₂w hwM
          let z₁M : (M : ZFClass.{u}) := ⟨z₁, hz₁M⟩
          let z₂M : (M : ZFClass.{u}) := ⟨z₂, hz₂M⟩
          refine ⟨z₁M, z₂M, (Delta0A.eval_ofIsDelta0 hMtr A0 hψD0 _).mp ?_⟩
          have hc : (fun i ↦ (Fin.snoc (α := fun _ ↦ (M : ZFClass.{u}))
              (Fin.snoc (α := fun _ ↦ (M : ZFClass.{u})) xs z₁M) z₂M i).val) =
              Fin.snoc (Fin.snoc vals z₁) z₂ := by
            funext idx; cases idx using Fin.lastCases with
            | last => simp [z₂M]
            | cast idx1 => cases idx1 using Fin.lastCases <;> simp [vals, z₁M]
          rwa [hc]
      have hR : (∃ z₁ : (jensen ρ : ZFClass.{u}), ∃ z₂ : (jensen ρ : ZFClass.{u}),
            ψ.Realize Empty.elim (Fin.snoc (Fin.snoc πxs z₁) z₂)) ↔
          ∃ w ∈ jensen ρ, θ2.Eval A (Fin.snoc (π ∘ vals) w) := by
        constructor
        · rintro ⟨z₁, z₂, hz⟩
          let w : ZFSet.{u} := {z₁.val, z₂.val}
          have hwJ : w ∈ jensen ρ :=
            (isRudClosedSet_jensen_of_pos hρ).insert_mem z₁.property
              ((isRudClosedSet_jensen_of_pos hρ).singleton_mem z₂.property)
          refine ⟨w, hwJ, (hθ2_eval A (π ∘ vals) w).mpr
            ⟨z₁.val, by simp [w], z₂.val, by simp [w], ?_⟩⟩
          have hc : (fun i ↦ (Fin.snoc (α := fun _ ↦ (jensen ρ : ZFClass.{u}))
              (Fin.snoc (α := fun _ ↦ (jensen ρ : ZFClass.{u})) πxs z₁) z₂ i).val) =
              Fin.snoc (Fin.snoc (π ∘ vals) z₁.val) z₂.val := by
            funext idx; cases idx using Fin.lastCases with
            | last => simp
            | cast idx1 => cases idx1 using Fin.lastCases <;> simp [πxs, vals]
          rw [← hc]
          exact (Delta0A.eval_ofIsDelta0 (isTransitive_jensen ρ) A hψD0 _).mpr hz
        · rintro ⟨w, hwJ, hw⟩
          obtain ⟨z₁, hz₁w, z₂, hz₂w, hψ⟩ := (hθ2_eval A (π ∘ vals) w).mp hw
          have hz₁J : z₁ ∈ jensen ρ := (isTransitive_jensen ρ).mem_trans hz₁w hwJ
          have hz₂J : z₂ ∈ jensen ρ := (isTransitive_jensen ρ).mem_trans hz₂w hwJ
          let z₁J : (jensen ρ : ZFClass.{u}) := ⟨z₁, hz₁J⟩
          let z₂J : (jensen ρ : ZFClass.{u}) := ⟨z₂, hz₂J⟩
          refine ⟨z₁J, z₂J,
            (Delta0A.eval_ofIsDelta0 (isTransitive_jensen ρ) A hψD0 _).mp ?_⟩
          have hc : (fun i ↦ (Fin.snoc (α := fun _ ↦ (jensen ρ : ZFClass.{u}))
              (Fin.snoc (α := fun _ ↦ (jensen ρ : ZFClass.{u})) πxs z₁J) z₂J i).val) =
              Fin.snoc (Fin.snoc (π ∘ vals) z₁) z₂ := by
            funext idx; cases idx using Fin.lastCases with
            | last => simp [z₂J]
            | cast idx1 => cases idx1 using Fin.lastCases <;> simp [πxs, vals, z₁J]
          rwa [hc]
      simp only [BoundedFormula.realize_ex]
      exact hL.trans ((hπ_s1 θ2 hvalsM).trans hR.symm))
  obtain ⟨ρ0, ⟨hρ0_le, hM_eq⟩, _⟩ := hcond
  have hM_ne : ∃ z, z ∈ M := by
    have h0J : (∅ : ZFSet.{u}) ∈ jensen ρ :=
      Ordinal.toZFSet_zero ▸ toZFSet_mem_jensen_iff.mpr
        (Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hρ).pos
    obtain ⟨z, hzM, _⟩ := (hπ_s1 (Delta0A.top : Delta0A 1) (xs := Fin.elim0)
      (fun i ↦ Fin.elim0 i)).mpr ⟨∅, h0J, by simp⟩
    exact ⟨z, hzM⟩
  have hρ0_pos : 0 < ρ0 := by
    by_contra h0
    have hρ00 : ρ0 = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    obtain ⟨z, hzM⟩ := hM_ne
    rw [hM_eq, hρ00, jensen_zero] at hzM
    exact notMem_empty z hzM
  have hEmb : IsSigma1EmbA ρ0 A0 ρ A π := by
    unfold IsSigma1EmbA
    rw [← hM_eq]
    exact ⟨hπJ, fun n φ xs hxs ↦ hπ_s1 φ hxs⟩
  have hFix : ∀ T : ZFSet.{u}, T.IsTransitive → (∀ t ∈ T, t ∈ H) →
      ∀ t ∈ T, t ∈ jensen ρ0 ∧ π t = t := by
    intro T hT hTH t ht
    rw [← hM_eq]
    refine ZFSet.inductionOn t (fun x ih hxT ↦ ?_) ht
    obtain ⟨x0, hx0M, hπx0⟩ := (hπ_surj x).mpr (hTH x hxT)
    have hx0_eq : x0 = x := by
      ext z
      constructor
      · intro hzx0
        have hzM : z ∈ M := hMtr.mem_trans hzx0 hx0M
        have hπzx : π z ∈ x := hπx0 ▸ (hπ_mem z hzM x0 hx0M).mp hzx0
        have hπzT : π z ∈ T := hT.mem_trans hπzx hxT
        obtain ⟨hπzM, hfix⟩ := ih (π z) hπzx hπzT
        have hzeq : z = π z := hπ_inj z hzM (π z) hπzM hfix.symm
        rwa [hzeq]
      · intro hzx
        have hzT : z ∈ T := hT.mem_trans hzx hxT
        obtain ⟨hzM, hfix⟩ := ih z hzx hzT
        exact (hπ_mem z hzM x0 hx0M).mpr (by rw [hfix, hπx0]; exact hzx)
    rw [hx0_eq] at hx0M hπx0
    exact ⟨hx0M, hπx0⟩
  refine ⟨ρ0, A0, π, hρ0_pos, hρ0_le, fun x hx ↦ hM_eq ▸ hx.1, hEmb,
    fun y ↦ by rw [← hM_eq]; exact hπ_surj y, hFix,
    fun hA ↦ isAmenable_of_sigma1EmbA (fun x hx ↦ hM_eq ▸ hx.1) hA hEmb⟩

end ZFSet
