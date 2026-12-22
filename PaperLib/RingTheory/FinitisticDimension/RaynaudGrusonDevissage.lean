module

public import PaperLib.RingTheory.FinitisticDimension.Simson

import PaperLib.RingTheory.Flat.Lazard
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension

/-!
# Mittag–Leffler Projectivity Criterion and Noetherian Countable Eklof Dévissage

This module provides the two structural dévissage engines underlying the Raynaud–Gruson bound
`FPD(T) ≤ ringKrullDim T` for commutative Noetherian rings:

1. **Product-tensor map and Bass–Raynaud–Gruson projectivity criterion (Stacks Project
   Tags 059E and 059K)**: for a commutative Noetherian ring `T` and a countably generated flat
   `T`-module `K`, we realize `K` as a sequential direct limit of finitely generated free modules
   via the filtered presentation category `Module.FiniteFreePresentation T K`, and prove
   `Module.projective_of_countable_flat_of_tensorPiMap_injective`: if the canonical map
   `Module.tensorPiMap K Q : K ⊗[T] (∀ m : ℕ, Q m) →ₗ[T] (∀ m : ℕ, K ⊗[T] Q m)` is injective for
   every sequence of `T`-modules `Q`, then `K` is projective over `T`.
2. **Noetherian countable Eklof dévissage**: using free complements on a finite projective
   resolution of length `d + 1` and transfinite countable Noetherian back-and-forth closure on the
   basis sets together with Eklof's filtration lemma
   (`ModuleCat.hasProjectiveDimensionLE_of_smooth_filtration`), we prove
   `ModuleCat.hasProjectiveDimensionLE_of_countable_free_resolution`: over a commutative Noetherian
   ring `T`, verifying `pd_T N ≤ d` for all modules `N` admitting an exact resolution of length
   `d + 1` by countably generated free `T`-modules suffices to deduce `pd_T M ≤ d` for arbitrary
   `M` with `pd_T M ≤ d + 1`.

## Main declarations

* `Module.tensorPiMap`, `Module.tensorPiMap_tmul`, `Module.tensorPiMap_injective_of_finsupp`,
  `Module.tensorPiMap_injective_of_free`: canonical map `K ⊗[R] (∀ i, Q i) → (∀ i, K ⊗[R] Q i)`
  and its injectivity for free modules.
* `Module.projective_of_countable_flat_of_tensorPiMap_injective`: Bass–Raynaud–Gruson /
  Stacks Tags 059E & 059K projectivity criterion for countably generated flat modules over a
  commutative Noetherian ring.
* `ModuleCat.hasProjectiveDimensionLE_of_countable_free_resolution`: Eklof reduction of the step
  `pd ≤ d + 1 → pd ≤ d` over a commutative Noetherian ring to modules admitting a resolution of
  length `d + 1` by countably generated free modules.
-/

@[expose] public section

open CategoryTheory TensorProduct LinearMap Submodule

/-! ### 1. The canonical product-tensor map -/

section TensorPiMap

universe u v w u_q

variable {R : Type u} [CommSemiring R]

/-- The canonical `R`-linear map `K ⊗[R] (∀ i, Q i) →ₗ[R] (∀ i, K ⊗[R] Q i)` sending
`k ⊗ q ↦ fun i ↦ k ⊗ q i`. -/
noncomputable def Module.tensorPiMap (K : Type v) [AddCommMonoid K] [Module R K]
    {ι : Type w} (Q : ι → Type u_q) [∀ i, AddCommMonoid (Q i)] [∀ i, Module R (Q i)] :
    (K ⊗[R] (∀ i, Q i)) →ₗ[R] (∀ i, K ⊗[R] Q i) :=
  TensorProduct.lift
    { toFun := fun k ↦
        { toFun := fun q i ↦ k ⊗ₜ[R] q i
          map_add' := fun q₁ q₂ ↦ by ext i; exact TensorProduct.tmul_add k (q₁ i) (q₂ i)
          map_smul' := fun r q ↦ by ext i; exact TensorProduct.tmul_smul r k (q i) }
      map_add' := fun k₁ k₂ ↦ LinearMap.ext fun q ↦ by
        ext i; exact TensorProduct.add_tmul k₁ k₂ (q i)
      map_smul' := fun r k ↦ LinearMap.ext fun q ↦ by
        ext i; exact TensorProduct.smul_tmul' r k (q i) }

/-- Definitional expansion of `Module.tensorPiMap`. -/
theorem Module.tensorPiMap_def (K : Type v) [AddCommMonoid K] [Module R K]
    {ι : Type w} (Q : ι → Type u_q) [∀ i, AddCommMonoid (Q i)] [∀ i, Module R (Q i)] :
    Module.tensorPiMap (R := R) K Q =
      TensorProduct.lift
        { toFun := fun k ↦
            { toFun := fun q i ↦ k ⊗ₜ[R] q i
              map_add' := fun q₁ q₂ ↦ by ext i; exact TensorProduct.tmul_add k (q₁ i) (q₂ i)
              map_smul' := fun r q ↦ by ext i; exact TensorProduct.tmul_smul r k (q i) }
          map_add' := fun k₁ k₂ ↦ LinearMap.ext fun q ↦ by
            ext i; exact TensorProduct.add_tmul k₁ k₂ (q i)
          map_smul' := fun r k ↦ LinearMap.ext fun q ↦ by
            ext i; exact TensorProduct.smul_tmul' r k (q i) } :=
  rfl

/-- Evaluation of `Module.tensorPiMap` on a pure tensor. -/
@[simp, grind =]
theorem Module.tensorPiMap_tmul {K : Type v} [AddCommMonoid K] [Module R K]
    {ι : Type w} {Q : ι → Type u_q} [∀ i, AddCommMonoid (Q i)] [∀ i, Module R (Q i)]
    (k : K) (q : ∀ i, Q i) (i : ι) :
    Module.tensorPiMap (R := R) K Q (k ⊗ₜ[R] q) i = k ⊗ₜ[R] q i :=
  rfl

/-- Naturality of `Module.tensorPiMap` in the first variable. -/
theorem Module.tensorPiMap_rTensor {K₁ : Type v} {K₂ : Type*} [AddCommMonoid K₁] [Module R K₁]
    [AddCommMonoid K₂] [Module R K₂] {ι : Type w} {Q : ι → Type u_q}
    [∀ i, AddCommMonoid (Q i)] [∀ i, Module R (Q i)]
    (f : K₁ →ₗ[R] K₂) (z : K₁ ⊗[R] (∀ i, Q i)) (i : ι) :
    Module.tensorPiMap (R := R) K₂ Q (f.rTensor (∀ j, Q j) z) i =
      f.rTensor (Q i) (Module.tensorPiMap (R := R) K₁ Q z i) := by
  induction z using TensorProduct.inductionOn with
  | tmul k q => rfl
  | add x y hx hy => simp [map_add, hx, hy]

/-- For a free module `α →₀ R`, the canonical product-tensor map is injective. -/
theorem Module.tensorPiMap_injective_of_finsupp {α : Type v}
    {ι : Type w} (Q : ι → Type u_q) [∀ i, AddCommMonoid (Q i)] [∀ i, Module R (Q i)] :
    Function.Injective (Module.tensorPiMap (R := R) (α →₀ R) Q) := by
  classical
  let eL : ((α →₀ R) ⊗[R] (∀ i, Q i)) ≃ₗ[R] (α →₀ (∀ i, Q i)) :=
    TensorProduct.finsuppScalarLeft R (∀ i, Q i) α
  let eR (i : ι) : ((α →₀ R) ⊗[R] Q i) ≃ₗ[R] (α →₀ Q i) :=
    TensorProduct.finsuppScalarLeft R (Q i) α
  have hcomp : ∀ (z : (α →₀ R) ⊗[R] (∀ i, Q i)) (i : ι) (a : α),
      eR i (Module.tensorPiMap (R := R) (α →₀ R) Q z i) a = eL z a i := by
    intro z i a
    induction z using TensorProduct.inductionOn with
    | tmul f q =>
      change (TensorProduct.finsuppScalarLeft R (Q i) α (f ⊗ₜ[R] q i)) a =
        (TensorProduct.finsuppScalarLeft R (∀ j, Q j) α (f ⊗ₜ[R] q)) a i
      simp
    | add x y hx hy => simp [map_add, hx, hy]
  intro z₁ z₂ h
  apply eL.injective
  ext a i
  rw [← hcomp z₁ i a, ← hcomp z₂ i a, h]

/-- For any free `R`-module `F`, the canonical product-tensor map is injective. -/
theorem Module.tensorPiMap_injective_of_free
    {F : Type v} [AddCommMonoid F] [Module R F] [Module.Free R F]
    {ι : Type w} (Q : ι → Type u_q) [∀ i, AddCommMonoid (Q i)] [∀ i, Module R (Q i)] :
    Function.Injective (Module.tensorPiMap (R := R) F Q) := by
  let b := Module.Free.chooseBasis R F
  let e : F ≃ₗ[R] (Module.Free.ChooseBasisIndex R F →₀ R) := b.repr
  intro z₁ z₂ h
  have h1 : e.toLinearMap.rTensor (∀ i, Q i) z₁ = e.toLinearMap.rTensor (∀ i, Q i) z₂ := by
    apply Module.tensorPiMap_injective_of_finsupp (R := R) Q
    ext i
    rw [Module.tensorPiMap_rTensor, Module.tensorPiMap_rTensor, h]
  have h2 := congrArg (e.symm.toLinearMap.rTensor (∀ i, Q i)) h1
  simpa [← LinearMap.rTensor_comp_apply] using h2

end TensorPiMap

/-! ### 2. Sequential free approximation and Bass–Raynaud–Gruson projectivity criterion -/

section MittagLefflerProjective

universe u

variable {T : Type u} [CommRing T]

/-- Iterated composition of sequential linear maps `f n : M n →ₗ[T] M (n + 1)` for `n ≤ m`. -/
private noncomputable def seqMap {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module T (M n)]
    (f : ∀ n, M n →ₗ[T] M (n + 1)) : ∀ (n m : ℕ), n ≤ m → M n →ₗ[T] M m :=
  fun n m h ↦ match m with
    | 0 => (Nat.eq_zero_of_le_zero h) ▸ LinearMap.id
    | k + 1 =>
      if heq : n = k + 1 then heq ▸ LinearMap.id
      else (f k).comp (seqMap f n k (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)))

private lemma seqMap_self {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module T (M n)]
    (f : ∀ n, M n →ₗ[T] M (n + 1)) (n : ℕ) : seqMap f n n le_rfl = LinearMap.id := by
  cases n with | zero => rfl | succ k => simp [seqMap]

private lemma seqMap_succ {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module T (M n)]
    (f : ∀ n, M n →ₗ[T] M (n + 1)) {n m : ℕ} (h : n ≤ m) :
    seqMap f n (m + 1) (h.trans m.le_succ) = (f m).comp (seqMap f n m h) := by
  have hne : n ≠ m + 1 := by omega
  simp [seqMap, hne]

private lemma seqMap_comp {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module T (M n)]
    (f : ∀ n, M n →ₗ[T] M (n + 1)) {n m k : ℕ} (h₁ : n ≤ m) (h₂ : m ≤ k) :
    (seqMap f m k h₂).comp (seqMap f n m h₁) = seqMap f n k (h₁.trans h₂) := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h₂; obtain rfl := Nat.eq_zero_of_le_zero h₁
    simp [seqMap_self]
  | succ k ih =>
    rcases eq_or_lt_of_le h₂ with rfl | hlt
    · simp [seqMap_self]
    · have hmk : m ≤ k := Nat.le_of_lt_succ hlt
      rw [seqMap_succ f hmk, seqMap_succ f (h₁.trans hmk), LinearMap.comp_assoc, ih hmk]

private theorem instDirectedSystemSeqMap {M : ℕ → Type u}
    [∀ n, AddCommGroup (M n)] [∀ n, Module T (M n)] (f : ∀ n, M n →ₗ[T] M (n + 1)) :
    DirectedSystem M (seqMap f · · ·) where
  map_self n x := by rw [seqMap_self]; rfl
  map_map n m k h₁ h₂ x := by rw [← LinearMap.comp_apply, seqMap_comp]

private lemma seqMap_cocone_comp {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module T (M n)]
    {K : Type u} [AddCommGroup K] [Module T K]
    (f : ∀ n, M n →ₗ[T] M (n + 1)) (h : ∀ n, M n →ₗ[T] K)
    (hstep : ∀ n, (h (n + 1)).comp (f n) = h n) {n m : ℕ} (hnm : n ≤ m) :
    (h m).comp (seqMap f n m hnm) = h n := by
  induction m with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hnm; simp [seqMap_self]
  | succ m ih =>
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · simp [seqMap_self]
    · have hle : n ≤ m := Nat.le_of_lt_succ hlt
      rw [seqMap_succ f hle, ← LinearMap.comp_assoc, hstep m, ih hle]

private theorem exists_seqDirectLimitEquiv {M : ℕ → Type u}
    [∀ n, AddCommGroup (M n)] [∀ n, Module T (M n)]
    {K : Type u} [AddCommGroup K] [Module T K]
    (f : ∀ n, M n →ₗ[T] M (n + 1)) (h : ∀ n, M n →ₗ[T] K)
    (hcomm : ∀ n, (h (n + 1)).comp (f n) = h n)
    (hsurj : ∀ x : K, ∃ n y, h n y = x)
    (hker : ∀ n y, h n y = 0 → f n y = 0) :
    ∃ e : Module.DirectLimit M (seqMap f) ≃ₗ[T] K,
      ∀ (n : ℕ) (x : M n), e (Module.DirectLimit.of T ℕ M (seqMap f) n x) = h n x := by
  classical
  have _ : DirectedSystem M (seqMap f · · ·) := instDirectedSystemSeqMap f
  let ψ : Module.DirectLimit M (seqMap f) →ₗ[T] K :=
    Module.DirectLimit.lift T ℕ M (seqMap f) h fun i j hij x ↦ by
      rw [← LinearMap.comp_apply, seqMap_cocone_comp f h hcomm hij]
  have hbij : Function.Bijective ψ := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨m, y, rfl⟩ := Module.DirectLimit.exists_of z
      have hf0 : f m y = 0 := hker m y (by simpa [ψ] using hz)
      rw [← Module.DirectLimit.of_f (hij := m.le_succ)]
      have hstep : seqMap f m (m + 1) m.le_succ y = 0 := by
        rw [seqMap_succ f le_rfl, seqMap_self]; simpa using hf0
      rw [hstep, map_zero]
    · obtain ⟨m, y, rfl⟩ := hsurj x
      exact ⟨Module.DirectLimit.of T ℕ M (seqMap f) m y, by simp [ψ]⟩
  exact ⟨LinearEquiv.ofBijective ψ hbij, fun n x ↦ by simp [ψ]⟩

private noncomputable def seqDirectLimitEquiv {M : ℕ → Type u}
    [∀ n, AddCommGroup (M n)] [∀ n, Module T (M n)]
    {K : Type u} [AddCommGroup K] [Module T K]
    (f : ∀ n, M n →ₗ[T] M (n + 1)) (h : ∀ n, M n →ₗ[T] K)
    (hcomm : ∀ n, (h (n + 1)).comp (f n) = h n)
    (hsurj : ∀ x : K, ∃ n y, h n y = x)
    (hker : ∀ n y, h n y = 0 → f n y = 0) :
    Module.DirectLimit M (seqMap f) ≃ₗ[T] K :=
  (exists_seqDirectLimitEquiv f h hcomm hsurj hker).choose

private lemma seqDirectLimitEquiv_of {M : ℕ → Type u}
    [∀ n, AddCommGroup (M n)] [∀ n, Module T (M n)]
    {K : Type u} [AddCommGroup K] [Module T K]
    (f : ∀ n, M n →ₗ[T] M (n + 1)) (h : ∀ n, M n →ₗ[T] K)
    (hcomm : ∀ n, (h (n + 1)).comp (f n) = h n)
    (hsurj : ∀ x : K, ∃ n y, h n y = x)
    (hker : ∀ n y, h n y = 0 → f n y = 0)
    (n : ℕ) (x : M n) :
    seqDirectLimitEquiv f h hcomm hsurj hker (Module.DirectLimit.of T ℕ M (seqMap f) n x) =
      h n x :=
  (exists_seqDirectLimitEquiv f h hcomm hsurj hker).choose_spec n x

/-- Over a commutative Noetherian ring `T`, every countably generated flat `T`-module `K` admits a
sequential presentation by finitely generated free modules `Fin (r n) →₀ T` whose direct limit is
`K`. -/
private theorem exists_seq_fin_finsupp_of_countable_flat [IsNoetherianRing T]
    {K : Type u} [AddCommGroup K] [Module T K] [Module.Flat T K]
    (hcount : ∃ s : Set K, s.Countable ∧ Submodule.span T s = ⊤) :
    ∃ (r : ℕ → ℕ) (fStep : ∀ n : ℕ, (Fin (r n) →₀ T) →ₗ[T] (Fin (r (n + 1)) →₀ T))
      (h : ∀ n : ℕ, (Fin (r n) →₀ T) →ₗ[T] K),
      (∀ n, (h (n + 1)).comp (fStep n) = h n) ∧
      (∀ x : K, ∃ n y, h n y = x) ∧
      (∀ n y, h n y = 0 → fStep n y = 0) := by
  classical
  obtain ⟨s, hs_count, hs_span⟩ := hcount
  obtain ⟨gen, hgen⟩ : ∃ gen : ℕ → K, s ⊆ Set.range gen := by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ ↦ 0, Set.empty_subset _⟩
    · exact ⟨(hs_count.exists_eq_range hne).choose, (hs_count.exists_eq_range hne).choose_spec.le⟩
  have hspan_gen : Submodule.span T (Set.range gen) = ⊤ :=
    top_unique (hs_span ▸ Submodule.span_mono hgen)
  let nextPres (n : ℕ) (P : Module.FiniteFreePresentation T K) :
      Σ Q : Module.FiniteFreePresentation T K,
        { u : P ⟶ Q // (∃ x, Q.hom x = gen n) ∧ (∀ y, P.hom y = 0 → u.linearMap y = 0) } := by
    let P' := P.coprod (Module.FiniteFreePresentation.single T (gen n))
    have hfg : (LinearMap.ker P'.hom).FG := IsNoetherian.noetherian _
    let S := hfg.choose
    have hS : Submodule.span T (S : Set _) = LinearMap.ker P'.hom := hfg.choose_spec
    let eS := S.equivFin
    let Z := Module.FiniteFreePresentation.zero T K S.card
    let v₁ : Z ⟶ P' :=
      { linearMap := 0
        comm := LinearMap.ext fun _ ↦ by
          rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
            Module.FiniteFreePresentation.zero_hom, LinearMap.zero_apply] }
    let v₂ : Z ⟶ P' :=
      { linearMap := Finsupp.linearCombination T fun i : Fin Z.rank ↦ (eS.symm i).val
        comm := Finsupp.lhom_ext fun i r ↦ by
          have hmem : (eS.symm i).val ∈ LinearMap.ker P'.hom :=
            hS ▸ Submodule.subset_span (eS.symm i).property
          rw [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul,
            LinearMap.mem_ker.mp hmem, smul_zero, Module.FiniteFreePresentation.zero_hom,
            LinearMap.zero_apply] }
    let Q := IsFiltered.coeq v₁ v₂
    let w : P' ⟶ Q := IsFiltered.coeqHom v₁ v₂
    have hw : v₁ ≫ w = v₂ ≫ w := IsFiltered.coeq_condition v₁ v₂
    have hker_w : ∀ z ∈ LinearMap.ker P'.hom, w.linearMap z = 0 := fun z hz ↦ by
      rw [← hS] at hz
      refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun r a _ ha ↦ by simp [ha]) hz
      let j : Fin Z.rank := eS ⟨x, hx⟩
      have h1 := LinearMap.congr_fun (congrArg Module.FiniteFreePresentation.Hom.linearMap hw)
        (Finsupp.single j 1)
      change w.linearMap 0 = w.linearMap
        (Finsupp.linearCombination T (fun i : Fin Z.rank ↦ (eS.symm i).val)
          (Finsupp.single j 1)) at h1
      rw [map_zero, Finsupp.linearCombination_single, one_smul,
        congrArg Subtype.val (eS.symm_apply_apply ⟨x, hx⟩)] at h1
      exact h1.symm
    refine ⟨Q, (P.inl _) ≫ w,
      ⟨w.linearMap ((P.inr _).linearMap (Module.FiniteFreePresentation.singleGen T (gen n))), ?_⟩,
      fun y hy ↦ hker_w _ ?_⟩
    · rw [Module.FiniteFreePresentation.hom_comp_linearMap_apply,
        Module.FiniteFreePresentation.hom_comp_linearMap_apply,
        Module.FiniteFreePresentation.single_hom_singleGen]
    · rw [LinearMap.mem_ker, Module.FiniteFreePresentation.hom_comp_linearMap_apply]; exact hy
  let seqP : ℕ → Module.FiniteFreePresentation T K :=
    Nat.rec (Module.FiniteFreePresentation.zero T K 0) fun n P ↦ (nextPres n P).1
  let fStep (n : ℕ) : (Fin (seqP n).rank →₀ T) →ₗ[T] (Fin (seqP (n + 1)).rank →₀ T) :=
    (nextPres n (seqP n)).2.val.linearMap
  let h (n : ℕ) : (Fin (seqP n).rank →₀ T) →ₗ[T] K := (seqP n).hom
  have hcomm : ∀ n, (h (n + 1)).comp (fStep n) = h n := fun n ↦ (nextPres n (seqP n)).2.val.comm
  have hker : ∀ n y, h n y = 0 → fStep n y = 0 := fun n y ↦ (nextPres n (seqP n)).2.property.2 y
  have hsurj : ∀ x : K, ∃ n y, h n y = x := fun x ↦ by
    refine Submodule.span_induction ?_ ⟨0, 0, map_zero _⟩ ?_
      (fun r _ _ ⟨n, y, hy⟩ ↦ ⟨n, r • y, by rw [map_smul, hy]⟩)
      (hspan_gen ▸ Submodule.mem_top : x ∈ Submodule.span T (Set.range gen))
    · rintro _ ⟨n, rfl⟩
      exact ⟨n + 1, (nextPres n (seqP n)).2.property.1.choose, (nextPres n
          (seqP n)).2.property.1.choose_spec⟩
    · rintro _ _ _ _ ⟨n₁, y₁, rfl⟩ ⟨n₂, y₂, rfl⟩
      refine ⟨max n₁ n₂, seqMap fStep n₁ _ (le_max_left _ _) y₁ +
        seqMap fStep n₂ _ (le_max_right _ _) y₂, ?_⟩
      rw [map_add, ← LinearMap.comp_apply, seqMap_cocone_comp fStep h hcomm,
        ← LinearMap.comp_apply, seqMap_cocone_comp fStep h hcomm]
  exact ⟨fun n ↦ (seqP n).rank, fStep, h, hcomm, hsurj, hker⟩

/-- **Stacks Project Tag 059E (sequential finite-free form)**: if `K` is the sequential colimit of
finitely generated free modules `L n = Fin (r n) →₀ T` and `Module.tensorPiMap K Q` is injective
for every `Q : ℕ → Type u`, then the transition maps satisfy Mittag–Leffler factorization. -/
private theorem exists_retract_of_seq_fin_finsupp_of_tensorPiMap_injective
    {K : Type u} [AddCommGroup K] [Module T K]
    (r : ℕ → ℕ) (fStep : ∀ n : ℕ, (Fin (r n) →₀ T) →ₗ[T] (Fin (r (n + 1)) →₀ T))
    (h : ∀ n : ℕ, (Fin (r n) →₀ T) →ₗ[T] K)
    (hcomm : ∀ n, (h (n + 1)).comp (fStep n) = h n)
    (hsurj : ∀ x : K, ∃ n y, h n y = x)
    (hker : ∀ n y, h n y = 0 → fStep n y = 0)
    (hinj : ∀ Q : ℕ → Type u, [∀ m, AddCommGroup (Q m)] → [∀ m, Module T (Q m)] →
      Function.Injective (Module.tensorPiMap (R := T) K Q))
    (n : ℕ) :
    ∃ (m₀ : ℕ) (hnm₀ : n ≤ m₀), ∀ (k : ℕ) (hmk : m₀ ≤ k),
      ∃ ρ : (Fin (r k) →₀ T) →ₗ[T] (Fin (r m₀) →₀ T),
        ρ.comp (seqMap fStep n k (hnm₀.trans hmk)) = seqMap fStep n m₀ hnm₀ := by
  classical
  let L (m : ℕ) := Fin (r m) →₀ T
  have _ : DirectedSystem L (seqMap fStep · · ·) := instDirectedSystemSeqMap fStep
  let eLim : Module.DirectLimit L (seqMap fStep) ≃ₗ[T] K :=
    seqDirectLimitEquiv fStep h hcomm hsurj hker
  let RSub (m : ℕ) : Submodule T (Module.Dual T (L n)) :=
    LinearMap.range (LinearMap.dualMap (seqMap fStep n (n + m) (Nat.le_add_right n m)))
  let Q (m : ℕ) : Type u := Module.Dual T (L n) ⧸ RSub m
  let q (i : Fin (r n)) : ∀ m : ℕ, Q m := fun m ↦ (RSub m).mkQ (FunLike.evalLinearMap T (L n) i)
  have hdual_sum : ∀ {m : ℕ} (hle : n ≤ m) (j : Fin (r m)),
      (∑ i : Fin (r n), (seqMap fStep n m hle (Finsupp.single i 1) j) •
        (FunLike.evalLinearMap T (L n) i : Module.Dual T (L n))) =
        LinearMap.dualMap (seqMap fStep n m hle) (FunLike.evalLinearMap T (L m) j) := fun hle j ↦ by
    apply Finsupp.lhom_ext'; intro i₀; apply LinearMap.ext_ring
    simp only [LinearMap.coe_comp, LinearMap.coe_sum, LinearMap.coe_smul, Function.comp_apply,
      Finsupp.lsingle_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, LinearMap.dualMap_apply]
    change ∑ i, (seqMap fStep n _ hle (Finsupp.single i 1) j) *
        (Finsupp.single i₀ (1 : T) i) = seqMap fStep n _ hle (Finsupp.single i₀ 1) j
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; rw [Finsupp.single_eq_of_ne hi, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hsum_zero_stage : ∀ m : ℕ,
      (∑ i : Fin (r n),
        (seqMap fStep n (n + m) (Nat.le_add_right n m) (Finsupp.single i 1)) ⊗ₜ[T] q i m) =
        (0 : L (n + m) ⊗[T] Q m) := fun m ↦ by
    let g := seqMap fStep n (n + m) (Nat.le_add_right n m)
    have hexp (i : Fin (r n)) : g (Finsupp.single i 1) =
        ∑ j : Fin (r (n + m)), (g (Finsupp.single i 1) j) • Finsupp.single j (1 : T) := by
      ext j
      rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Finsupp.single_eq_of_ne (Ne.symm hk)]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    calc ∑ i : Fin (r n), (g (Finsupp.single i 1)) ⊗ₜ[T] q i m
        = ∑ i : Fin (r n), ∑ j : Fin (r (n + m)),
            (Finsupp.single j (1 : T)) ⊗ₜ[T] ((g (Finsupp.single i 1) j) • q i m) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          conv_lhs => rw [hexp i]
          rw [TensorProduct.sum_tmul]
          exact Finset.sum_congr rfl fun j _ ↦ TensorProduct.smul_tmul _ _ _
      _ = ∑ j : Fin (r (n + m)), (Finsupp.single j (1 : T)) ⊗ₜ[T]
            (∑ i : Fin (r n), (g (Finsupp.single i 1) j) • q i m) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (TensorProduct.tmul_sum _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by
          have hq0 : (∑ i : Fin (r n), (g (Finsupp.single i 1) j) • q i m) = 0 := by
            dsimp only [q]; simp only [← map_smul, ← map_sum]
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
              hdual_sum (Nat.le_add_right n m) j]
            exact LinearMap.mem_range_self _ _
          rw [hq0, TensorProduct.tmul_zero]
  let z : K ⊗[T] (∀ m, Q m) := ∑ i : Fin (r n), (h n (Finsupp.single i 1)) ⊗ₜ[T] q i
  have hz_pi : Module.tensorPiMap (R := T) K Q z = 0 := by
    ext m; rw [Pi.zero_apply]
    have hz_app : Module.tensorPiMap (R := T) K Q z m =
        ∑ i : Fin (r n), (h n (Finsupp.single i 1)) ⊗ₜ[T] q i m := by
      simp [z, map_sum, Finset.sum_apply]
    rw [hz_app]
    calc ∑ i : Fin (r n), (h n (Finsupp.single i 1)) ⊗ₜ[T] q i m
        = (h (n + m)).rTensor (Q m) (∑ i : Fin (r n),
            (seqMap fStep n (n + m) (Nat.le_add_right n m) (Finsupp.single i 1)) ⊗ₜ[T] q i m) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [LinearMap.rTensor_tmul, ← LinearMap.comp_apply, seqMap_cocone_comp fStep h hcomm]
      _ = 0 := by rw [hsum_zero_stage m, map_zero]
  have hz0 : z = 0 := hinj Q (hz_pi.trans (map_zero _).symm)
  let tLim : Module.DirectLimit (fun m ↦ L m ⊗[T] (∀ k, Q k))
      (fun i j hij ↦ (seqMap fStep i j hij).rTensor (∀ k, Q k)) ≃ₗ[T] (K ⊗[T] (∀ k, Q k)) :=
    (TensorProduct.directLimitLeft (seqMap fStep) (∀ k, Q k)).symm.trans
      (LinearEquiv.rTensor (∀ k, Q k) eLim)
  let z₀ : L n ⊗[T] (∀ k, Q k) := ∑ i : Fin (r n), (Finsupp.single i 1) ⊗ₜ[T] q i
  have htLim_z₀ : tLim (Module.DirectLimit.of T ℕ (fun m ↦ L m ⊗[T] (∀ k, Q k))
      (fun i j hij ↦ (seqMap fStep i j hij).rTensor (∀ k, Q k)) n z₀) = z := by
    simp only [tLim, z₀, z, LinearEquiv.trans_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (LinearEquiv.rTensor (∀ k, Q k) eLim)
      ((TensorProduct.directLimitLeft (seqMap fStep) (∀ k, Q k)).symm
        (Module.DirectLimit.of _ _ _ _ n ((Finsupp.single i 1) ⊗ₜ[T] q i))) = _
    rw [TensorProduct.directLimitLeft_symm_of_tmul, LinearEquiv.rTensor_tmul]
    dsimp only [eLim]
    rw [seqDirectLimitEquiv_of]
  have hof0 : Module.DirectLimit.of T ℕ (fun m ↦ L m ⊗[T] (∀ k, Q k))
      (fun i j hij ↦ (seqMap fStep i j hij).rTensor (∀ k, Q k)) n z₀ = 0 :=
    tLim.injective (htLim_z₀.trans (hz0.trans (map_zero tLim).symm))
  obtain ⟨m₀, hnm₀, hm₀⟩ := Module.DirectLimit.of.zero_exact hof0
  refine ⟨m₀, hnm₀, fun k hmk ↦ ?_⟩
  let m : ℕ := k - n
  have hnm_eq : n + m = k := Nat.add_sub_of_le (hnm₀.trans hmk)
  have hmem_range : ∀ j : Fin (r m₀),
      LinearMap.dualMap (seqMap fStep n m₀ hnm₀) (FunLike.evalLinearMap T (L m₀) j) ∈
        LinearMap.range (LinearMap.dualMap (seqMap fStep n k (hnm₀.trans hmk))) := fun j ↦ by
    let evalJ : (L m₀ ⊗[T] (∀ l, Q l)) →ₗ[T] (∀ l, Q l) :=
      (FunLike.evalLinearMap T (Fin (r m₀) →₀ (∀ l, Q l)) j).comp
        (TensorProduct.finsuppScalarLeft T (∀ l, Q l) (Fin (r m₀))).toLinearMap
    have hj0 := congrArg (fun t ↦ evalJ t m) hm₀
    dsimp only [z₀] at hj0
    rw [map_sum, map_sum, Finset.sum_apply, map_zero, Pi.zero_apply] at hj0
    have hterm (i : Fin (r n)) :
        evalJ ((seqMap fStep n m₀ hnm₀).rTensor (∀ k, Q k) ((Finsupp.single i 1) ⊗ₜ[T] q i)) m =
          (seqMap fStep n m₀ hnm₀ (Finsupp.single i 1) j) • q i m := by
      dsimp only [evalJ]
      rw [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          FunLike.evalLinearMap_apply,
        TensorProduct.finsuppScalarLeft_apply_tmul_apply, Pi.smul_apply]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i] at hj0
    dsimp only [q] at hj0; simp only [← map_smul, ← map_sum] at hj0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hdual_sum hnm₀ j] at hj0
    have hrange_eq : ∀ (k' : ℕ) (he : n + m = k') (hle' : n ≤ k'),
        LinearMap.range (LinearMap.dualMap (seqMap fStep n (n + m) (Nat.le_add_right n m))) =
          LinearMap.range (LinearMap.dualMap (seqMap fStep n k' hle')) := by rintro _ rfl _; rfl
    rwa [← hrange_eq k hnm_eq (hnm₀.trans hmk)]
  choose φ hφ using hmem_range
  let ρ : L k →ₗ[T] L m₀ := ∑ j : Fin (r m₀), (Finsupp.lsingle j).comp (φ j)
  refine ⟨ρ, LinearMap.ext fun x ↦ ?_⟩
  ext j
  change FunLike.evalLinearMap T (L m₀) j (ρ (seqMap fStep n k (hnm₀.trans hmk) x)) =
    seqMap fStep n m₀ hnm₀ x j
  simp only [ρ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, map_sum,
    FunLike.evalLinearMap_apply, Finsupp.lsingle_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finsupp.single_eq_same]
    have h := LinearMap.congr_fun (hφ j) x
    rw [LinearMap.dualMap_apply, LinearMap.dualMap_apply] at h
    exact h
  · intro i _ hi; exact Finsupp.single_eq_of_ne (Ne.symm hi)
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

/-- **Stacks Project Tag 059K (explicit Mittag–Leffler telescope splitting)**: if `K` is the
sequential colimit of finite free modules `L n = Fin (r n) →₀ T` whose transition maps satisfy the
Mittag–Leffler factorization property, then `K` is projective over `T`. -/
private theorem projective_of_seq_fin_finsupp_of_retract
    {K : Type u} [AddCommGroup K] [Module T K]
    (r : ℕ → ℕ) (fStep : ∀ n : ℕ, (Fin (r n) →₀ T) →ₗ[T] (Fin (r (n + 1)) →₀ T))
    (h : ∀ n : ℕ, (Fin (r n) →₀ T) →ₗ[T] K)
    (hcomm : ∀ n, (h (n + 1)).comp (fStep n) = h n)
    (hsurj : ∀ x : K, ∃ n y, h n y = x)
    (hker : ∀ n y, h n y = 0 → fStep n y = 0)
    (hML : ∀ n : ℕ, ∃ (m₀ : ℕ) (hnm₀ : n ≤ m₀), ∀ (k : ℕ) (hmk : m₀ ≤ k),
      ∃ ρ : (Fin (r k) →₀ T) →ₗ[T] (Fin (r m₀) →₀ T),
        ρ.comp (seqMap fStep n k (hnm₀.trans hmk)) = seqMap fStep n m₀ hnm₀) :
    Module.Projective T K := by
  classical
  let c : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ max (prev + 1) (hML prev).choose
  have hc_lt : ∀ k : ℕ, c k < c (k + 1) := fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left (c k + 1) _)
  have hc_ge_id : ∀ k : ℕ, k ≤ c k := (strictMono_nat_of_lt_succ hc_lt).id_le
  let M (k : ℕ) : Type u := Fin (r (c k)) →₀ T
  let f (k : ℕ) : M k →ₗ[T] M (k + 1) := seqMap fStep (c k) (c (k + 1)) (hc_lt k).le
  let hM (k : ℕ) : M k →ₗ[T] K := h (c k)
  have hf_comm : ∀ k, (hM (k + 1)).comp (f k) = hM k := fun k ↦
    seqMap_cocone_comp fStep h hcomm (hc_lt k).le
  have h2step : ∀ k : ℕ, ∃ ρ : M (k + 2) →ₗ[T] M (k + 1), ρ.comp ((f (k + 1)).comp (f k)) = f k :=
    fun k ↦ by
      let m₀ := (hML (c k)).choose
      have hnm₀ : c k ≤ m₀ := (hML (c k)).choose_spec.1
      have hm₀_c1 : m₀ ≤ c (k + 1) := le_max_right _ _
      obtain ⟨ρ₀, hρ₀⟩ := (hML (c k)).choose_spec.2 (c (k + 2)) (hm₀_c1.trans (hc_lt (k + 1)).le)
      refine ⟨(seqMap fStep m₀ (c (k + 1)) hm₀_c1).comp ρ₀, ?_⟩
      rw [LinearMap.comp_assoc, show (f (k + 1)).comp (f k) =
          seqMap fStep (c k) (c (k + 2)) ((hc_lt k).le.trans (hc_lt (k + 1)).le) from
        seqMap_comp fStep _ _, hρ₀, seqMap_comp fStep hnm₀ hm₀_c1]
  let F := (Σ k : ℕ, Fin (r (c k))) →₀ T
  let ι (k : ℕ) : M k →ₗ[T] F :=
    Finsupp.lmapDomain T T fun i : Fin (r (c k)) ↦ (⟨k, i⟩ : Σ m : ℕ, Fin (r (c m)))
  let ψ : F →ₗ[T] K := Finsupp.linearCombination T fun p ↦ hM p.1 (Finsupp.single p.2 1)
  let δ : F →ₗ[T] F := Finsupp.linearCombination T fun p ↦
    (ι p.1 - (ι (p.1 + 1)).comp (f p.1)) (Finsupp.single p.2 1)
  have hψ_ι (k : ℕ) : ψ.comp (ι k) = hM k := by
    apply Finsupp.lhom_ext'; intro i; apply LinearMap.ext_ring
    rw [LinearMap.comp_apply, Finsupp.lsingle_apply]
    change ψ (Finsupp.lmapDomain T T (fun j ↦ (⟨k, j⟩ : Σ m, Fin (r (c m))))
      (Finsupp.single i 1)) = _
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    dsimp only [ψ]; rw [Finsupp.linearCombination_single, one_smul]; rfl
  have hδ_ι (k : ℕ) : δ.comp (ι k) = ι k - (ι (k + 1)).comp (f k) := by
    apply Finsupp.lhom_ext'; intro i; apply LinearMap.ext_ring
    rw [LinearMap.comp_apply, Finsupp.lsingle_apply]
    change δ (Finsupp.lmapDomain T T (fun j ↦ (⟨k, j⟩ : Σ m, Fin (r (c m))))
      (Finsupp.single i 1)) = _
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    dsimp only [δ]; rw [Finsupp.linearCombination_single, one_smul]; simp
  have hψ_δ : ψ.comp δ = 0 := by
    apply Finsupp.lhom_ext'; rintro ⟨k, i⟩; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, δ, Finsupp.linearCombination_single,
      one_smul, LinearMap.sub_apply, map_sub, LinearMap.zero_apply]
    rw [show ψ (ι k (Finsupp.single i 1)) = hM k (Finsupp.single i 1) from
        LinearMap.congr_fun (hψ_ι k) (Finsupp.single i 1),
      show ψ (ι (k + 1) (f k (Finsupp.single i 1))) = hM (k + 1) (f k (Finsupp.single i 1)) from
        LinearMap.congr_fun (hψ_ι (k + 1)) (f k (Finsupp.single i 1)),
      ← LinearMap.comp_apply, hf_comm k, sub_self]
  let t (k : ℕ) (φ : M (k + 1) →ₗ[T] F) : M k →ₗ[T] F := φ.comp (f k)
  let B (k : ℕ) : Set (M k →ₗ[T] F) := Set.range (t k)
  have ht_surj : ∀ (k : ℕ) (b : M k →ₗ[T] F), b ∈ B k → ∃ b' ∈ B (k + 1), t k b' = b := by
    rintro k _ ⟨φ, rfl⟩; obtain ⟨ρ, hρ⟩ := h2step k
    exact ⟨t (k + 1) (φ.comp ρ), ⟨φ.comp ρ, rfl⟩, by
      change ((φ.comp ρ).comp (f (k + 1))).comp (f k) = φ.comp (f k)
      rw [LinearMap.comp_assoc, LinearMap.comp_assoc, hρ]⟩
  let zRec (n : ℕ) : ∀ m : ℕ, { b : M m →ₗ[T] F // n ≤ m → b ∈ B m } :=
    Nat.rec
      (if hn0 : n = 0 then ⟨t 0 (ι 1), fun _ ↦ ⟨ι 1, rfl⟩⟩
       else ⟨0, fun h ↦ absurd (Nat.eq_zero_of_le_zero h) hn0⟩)
      fun m prev ↦
        if heq : n = m + 1 then ⟨t (m + 1) (ι (m + 2)), fun _ ↦ ⟨ι (m + 2), rfl⟩⟩
        else if hnm : n ≤ m then
          ⟨(ht_surj m prev.val (prev.property hnm)).choose,
            fun _ ↦ (ht_surj m prev.val (prev.property hnm)).choose_spec.1⟩
        else ⟨0, fun h ↦ absurd (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)) hnm⟩
  let z (n m : ℕ) : M m →ₗ[T] F := (zRec n m).val
  have hz_diag (m : ℕ) : z m m = t m (ι (m + 1)) := by cases m <;> (dsimp only [z, zRec]; simp)
  have hz_step (n m : ℕ) (hnm : n ≤ m) : t m (z n (m + 1)) = z n m := by
    dsimp only [z, zRec]; have hne : n ≠ m + 1 := by omega
    simp only [hne, hnm, ↓reduceDIte]
    exact (ht_surj m (zRec n m).val ((zRec n m).property hnm)).choose_spec.2
  let u (m : ℕ) : M m →ₗ[T] F := -ι m + ∑ n ∈ Finset.range m, z n m
  have hu_eq (m : ℕ) : t m (u (m + 1)) - u m = ι m := by
    have ht_add : t m (u (m + 1)) =
        -t m (ι (m + 1)) + ∑ n ∈ Finset.range (m + 1), t m (z n (m + 1)) :=
      LinearMap.ext fun x ↦ by simp [t, u, LinearMap.coe_sum, Finset.sum_apply]
    rw [ht_add, Finset.sum_range_succ, hz_step m m le_rfl, hz_diag m,
      Finset.sum_congr rfl fun n hn ↦ hz_step n m (Nat.le_of_lt (Finset.mem_range.mp hn))]
    dsimp only [u]; abel
  let s (m : ℕ) : M m →ₗ[T] F := ι m + δ.comp (u m)
  have hs_comm (m : ℕ) : (s (m + 1)).comp (f m) = s m := by
    have htu : t m (u (m + 1)) = u m + ι m := LinearMap.ext fun x ↦
      eq_add_of_sub_eq' (LinearMap.congr_fun (hu_eq m) x)
    calc (s (m + 1)).comp (f m) = (ι (m + 1)).comp (f m) + δ.comp (t m (u (m + 1))) :=
          LinearMap.ext fun x ↦ by simp [s, t]
      _ = (ι (m + 1)).comp (f m) + δ.comp (u m) + (ι m - (ι (m + 1)).comp (f m)) := by
          rw [htu, LinearMap.comp_add, hδ_ι m, add_assoc]
      _ = ι m + δ.comp (u m) := by abel
  have hψ_s (m : ℕ) : ψ.comp (s m) = hM m := by
    rw [show s m = ι m + δ.comp (u m) from rfl, LinearMap.comp_add, hψ_ι m,
      ← LinearMap.comp_assoc, hψ_δ, LinearMap.zero_comp, add_zero]
  have _ : DirectedSystem M (seqMap f · · ·) := instDirectedSystemSeqMap f
  have hM_surj : ∀ x : K, ∃ k y, hM k y = x := fun x ↦ by
    obtain ⟨n, y, rfl⟩ := hsurj x
    refine ⟨n, seqMap fStep n (c n) (hc_ge_id n) y, ?_⟩
    rw [← LinearMap.comp_apply, seqMap_cocone_comp fStep h hcomm (hc_ge_id n)]
  have hM_ker : ∀ k y, hM k y = 0 → f k y = 0 := fun k y hy ↦ by
    have hlt : c k + 1 ≤ c (k + 1) := hc_lt k
    rw [show f k = (seqMap fStep (c k + 1) (c (k + 1)) hlt).comp
        (seqMap fStep (c k) (c k + 1) (c k).le_succ) from (seqMap_comp fStep _ hlt).symm,
      LinearMap.comp_apply, seqMap_succ fStep le_rfl, seqMap_self]
    simp [hker (c k) y hy]
  let eK : Module.DirectLimit M (seqMap f) ≃ₗ[T] K :=
    seqDirectLimitEquiv f hM hf_comm hM_surj hM_ker
  let sLim : Module.DirectLimit M (seqMap f) →ₗ[T] F :=
    Module.DirectLimit.lift T ℕ M (seqMap f) s fun i j hij x ↦ by
      rw [← LinearMap.comp_apply, seqMap_cocone_comp f s hs_comm hij]
  have _ : Module.Projective T F := inferInstance
  refine Module.Projective.of_split (sLim.comp eK.symm.toLinearMap) ψ (LinearMap.ext fun x ↦ ?_)
  obtain ⟨w, rfl⟩ := eK.surjective x
  obtain ⟨k, y, rfl⟩ := Module.DirectLimit.exists_of w
  change ψ (sLim (eK.symm (eK (Module.DirectLimit.of T ℕ M (seqMap f) k y)))) =
    eK (Module.DirectLimit.of T ℕ M (seqMap f) k y)
  rw [eK.symm_apply_apply]
  dsimp only [sLim, eK]
  rw [Module.DirectLimit.lift_of, seqDirectLimitEquiv_of]
  exact LinearMap.congr_fun (hψ_s k) y

/-- **Bass–Raynaud–Gruson / Stacks Project Tags 059E & 059K**: over a commutative Noetherian ring
`T`, every countably generated flat `T`-module `K` whose canonical product-tensor map
`Module.tensorPiMap K Q : K ⊗[T] (∀ m : ℕ, Q m) →ₗ[T] (∀ m : ℕ, K ⊗[T] Q m)` is injective for
every sequence of `T`-modules `Q` is projective over `T`. -/
theorem Module.projective_of_countable_flat_of_tensorPiMap_injective [IsNoetherianRing T]
    {K : Type u} [AddCommGroup K] [Module T K] [Module.Flat T K]
    (hcount : ∃ s : Set K, s.Countable ∧ Submodule.span T s = ⊤)
    (hinj : ∀ Q : ℕ → Type u, [∀ m, AddCommGroup (Q m)] → [∀ m, Module T (Q m)] →
      Function.Injective (Module.tensorPiMap (R := T) K Q)) :
    Module.Projective T K := by
  obtain ⟨r, fStep, h, hcomm, hsurj, hker⟩ :=
    exists_seq_fin_finsupp_of_countable_flat (T := T) hcount
  exact projective_of_seq_fin_finsupp_of_retract r fStep h hcomm hsurj hker
    (exists_retract_of_seq_fin_finsupp_of_tensorPiMap_injective r fStep h hcomm hsurj hker hinj)

end MittagLefflerProjective

/-! ### 3. Noetherian countable Eklof dévissage on free resolutions -/

section CountableFreeResolutionDevissage

open Cardinal
open scoped Ordinal

universe u

variable {T : Type u} [CommRing T]

/-- Every projective `T`-module `P : Type u` admits a free complement `idx →₀ T` such that
`P × (idx →₀ T) ≃ₗ[T] (idx →₀ T)` (Eilenberg swindle). -/
private theorem exists_free_stabilization_of_projective
    {P : Type u} [AddCommGroup P] [Module T P] [Module.Projective T P] :
    ∃ (idx : Type u), Nonempty ((P × (idx →₀ T)) ≃ₗ[T] (idx →₀ T)) := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective T P›
  let π₀ : (P →₀ T) →ₗ[T] P := Finsupp.linearCombination T _root_.id
  have hπ₀_s : π₀.comp s = LinearMap.id := hs
  let p₀ : (P →₀ T) →ₗ[T] (P →₀ T) := s.comp π₀
  have hp₀_idem : p₀.comp p₀ = p₀ := LinearMap.ext fun x ↦
    congrArg s (LinearMap.congr_fun hπ₀_s (π₀ x))
  let idx := ℕ × P
  let shift : (idx →₀ T) →ₗ[T] (idx →₀ T) :=
    Finsupp.lmapDomain T T fun np : idx ↦ (np.1 + 1, np.2)
  let unshift : (idx →₀ T) →ₗ[T] (idx →₀ T) :=
    Finsupp.linearCombination T fun np : idx ↦
      match np.1 with
      | 0 => 0
      | k + 1 => Finsupp.single (k, np.2) 1
  have hunshift_shift : unshift.comp shift = LinearMap.id := by
    apply Finsupp.lhom_ext'; intro ⟨k, p⟩; apply LinearMap.ext_ring; simp [shift, unshift]
  let j₀ : (P →₀ T) →ₗ[T] (idx →₀ T) := Finsupp.lmapDomain T T fun p : P ↦ (0, p)
  let pr₀ : (idx →₀ T) →ₗ[T] (P →₀ T) :=
    Finsupp.linearCombination T fun np : idx ↦
      if np.1 = 0 then Finsupp.single np.2 1 else 0
  have hpr₀_j₀ : pr₀.comp j₀ = LinearMap.id := by
    apply Finsupp.lhom_ext'; intro p; apply LinearMap.ext_ring; simp [j₀, pr₀]
  have hpr₀_shift : pr₀.comp shift = 0 := by
    apply Finsupp.lhom_ext'; intro ⟨k, p⟩; apply LinearMap.ext_ring; simp [pr₀, shift]
  have hj₀_pr₀_shift : j₀.comp pr₀ + shift.comp unshift = LinearMap.id := by
    apply Finsupp.lhom_ext'; intro ⟨k, p⟩; apply LinearMap.ext_ring
    cases k <;> simp [j₀, pr₀, shift, unshift]
  let jK (k : ℕ) : (P →₀ T) →ₗ[T] (idx →₀ T) := Finsupp.lmapDomain T T fun q : P ↦ (k, q)
  let diagP : (idx →₀ T) →ₗ[T] (idx →₀ T) :=
    Finsupp.linearCombination T fun np : idx ↦ jK np.1 (p₀ (Finsupp.single np.2 1))
  have hcomm_k (k : ℕ) : diagP.comp (jK k) = (jK k).comp p₀ := by
    apply Finsupp.lhom_ext'; intro q; apply LinearMap.ext_ring; simp [diagP, jK]
  have hdiagP_idem : diagP.comp diagP = diagP := by
    apply Finsupp.lhom_ext'; intro ⟨k, p⟩; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, diagP,
      Finsupp.linearCombination_single, one_smul]
    have h1 := LinearMap.congr_fun (hcomm_k k) (p₀ (Finsupp.single p 1))
    simp only [LinearMap.comp_apply] at h1
    rw [h1, show p₀ (p₀ (Finsupp.single p 1)) = p₀ (Finsupp.single p 1) from
      LinearMap.congr_fun hp₀_idem (Finsupp.single p 1)]
  have hshift_diagP : shift.comp diagP = diagP.comp shift := by
    apply Finsupp.lhom_ext'; intro ⟨k, p⟩; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, diagP, shift,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.linearCombination_single,
      one_smul]
    have hshift_jK : shift.comp (jK k) = jK (k + 1) := by
      apply Finsupp.lhom_ext'; intro q; apply LinearMap.ext_ring; simp [shift, jK]
    exact LinearMap.congr_fun hshift_jK (p₀ (Finsupp.single p 1))
  have hunshift_jK_zero : unshift.comp (jK 0) = 0 := by
    apply Finsupp.lhom_ext'; intro q; apply LinearMap.ext_ring; simp [unshift, jK]
  have hunshift_diagP : unshift.comp diagP = diagP.comp unshift := by
    apply Finsupp.lhom_ext'; intro ⟨k, p⟩; apply LinearMap.ext_ring
    cases k with
    | zero =>
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, diagP, unshift,
        Finsupp.linearCombination_single, one_smul, map_zero]
      exact LinearMap.congr_fun hunshift_jK_zero (p₀ (Finsupp.single p 1))
    | succ k =>
      have hunshift_jK_succ : unshift.comp (jK (k + 1)) = jK k := by
        apply Finsupp.lhom_ext'; intro q; apply LinearMap.ext_ring; simp [unshift, jK]
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, diagP, unshift,
        Finsupp.linearCombination_single, one_smul]
      exact LinearMap.congr_fun hunshift_jK_succ (p₀ (Finsupp.single p 1))
  have hpr₀_diagP : pr₀.comp diagP = p₀.comp pr₀ := by
    apply Finsupp.lhom_ext'; intro ⟨k, p⟩; apply LinearMap.ext_ring
    cases k with
    | zero =>
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, diagP,
        Finsupp.linearCombination_single, one_smul, pr₀, ↓reduceIte]
      exact LinearMap.congr_fun hpr₀_j₀ (p₀ (Finsupp.single p 1))
    | succ k =>
      have hpr₀_jK_succ : pr₀.comp (jK (k + 1)) = 0 := by
        apply Finsupp.lhom_ext'; intro q; apply LinearMap.ext_ring; simp [pr₀, jK]
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, diagP,
        Finsupp.linearCombination_single, one_smul, pr₀, Nat.succ_ne_zero, ↓reduceIte, map_zero]
      exact LinearMap.congr_fun hpr₀_jK_succ (p₀ (Finsupp.single p 1))
  have hd_d : ∀ z, diagP (diagP z) = diagP z := LinearMap.congr_fun hdiagP_idem
  have hπs : ∀ p, π₀ (s p) = p := LinearMap.congr_fun hπ₀_s
  refine ⟨idx, ⟨{
    toFun := fun pw ↦ j₀ (s pw.1) + (pw.2 - diagP pw.2) + shift (diagP pw.2)
    invFun := fun z ↦ (π₀ (pr₀ z), unshift (diagP z) + (z - diagP z))
    left_inv := fun ⟨p, w⟩ ↦ by
      have hsd : diagP (shift (diagP w)) = shift (diagP w) := by
        rw [← LinearMap.comp_apply, ← hshift_diagP, LinearMap.comp_apply, hd_d]
      have hdj : diagP (j₀ (s p)) = j₀ (s p) := by
        change diagP (jK 0 (s p)) = jK 0 (s p)
        rw [← LinearMap.comp_apply, hcomm_k 0, LinearMap.comp_apply]
        congr 1; change s (π₀ (s p)) = s p; rw [hπs p]
      have hd_z : diagP (j₀ (s p) + (w - diagP w) + shift (diagP w)) =
          j₀ (s p) + shift (diagP w) := by
        rw [map_add, map_add, map_sub, hdj, hd_d, sub_self, add_zero, hsd]
      apply Prod.ext
      · change π₀ (pr₀ (j₀ (s p) + (w - diagP w) + shift (diagP w))) = p
        rw [map_add, map_add, map_add, map_add, map_sub, map_sub,
          show pr₀ (j₀ (s p)) = s p from LinearMap.congr_fun hpr₀_j₀ (s p),
          show pr₀ (diagP w) = p₀ (pr₀ w) from LinearMap.congr_fun hpr₀_diagP w,
          show pr₀ (shift (diagP w)) = 0 from LinearMap.congr_fun hpr₀_shift (diagP w),
          map_zero, add_zero, hπs p]
        change p + (π₀ (pr₀ w) - π₀ (s (π₀ (pr₀ w)))) = p
        rw [hπs (π₀ (pr₀ w)), sub_self, add_zero]
      · change unshift (diagP (j₀ (s p) + (w - diagP w) + shift (diagP w))) +
            ((j₀ (s p) + (w - diagP w) + shift (diagP w)) -
              diagP (j₀ (s p) + (w - diagP w) + shift (diagP w))) = w
        rw [hd_z, map_add, show unshift (j₀ (s p)) = 0 from
            LinearMap.congr_fun hunshift_jK_zero (s p),
          zero_add, show unshift (shift (diagP w)) = diagP w from
            LinearMap.congr_fun hunshift_shift (diagP w)]
        abel
    right_inv := fun z ↦ by
      have hud : diagP (unshift (diagP z)) = unshift (diagP z) := by
        rw [← LinearMap.comp_apply, ← hunshift_diagP, LinearMap.comp_apply, hd_d]
      have hd_w : diagP (unshift (diagP z) + (z - diagP z)) = unshift (diagP z) := by
        rw [map_add, map_sub, hud, hd_d, sub_self, add_zero]
      change j₀ (s (π₀ (pr₀ z))) + ((unshift (diagP z) + (z - diagP z)) -
          diagP (unshift (diagP z) + (z - diagP z))) +
        shift (diagP (unshift (diagP z) + (z - diagP z))) = z
      rw [hd_w]
      have hjp : j₀ (s (π₀ (pr₀ z))) = j₀ (pr₀ (diagP z)) := by
        congr 1; exact (LinearMap.congr_fun hpr₀_diagP z).symm
      rw [hjp]
      have hfull := LinearMap.congr_fun hj₀_pr₀_shift (diagP z)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hfull
      calc j₀ (pr₀ (diagP z)) + (unshift (diagP z) + (z - diagP z) - unshift (diagP z)) +
            shift (unshift (diagP z))
          = (j₀ (pr₀ (diagP z)) + shift (unshift (diagP z))) + (z - diagP z) := by abel
        _ = diagP z + (z - diagP z) := by rw [hfull]
        _ = z := by abel
    map_add' := fun a b ↦ by
      change j₀ (s (a.1 + b.1)) + ((a.2 + b.2) - diagP (a.2 + b.2)) + shift (diagP (a.2 + b.2)) =
        (j₀ (s a.1) + (a.2 - diagP a.2) + shift (diagP a.2)) +
          (j₀ (s b.1) + (b.2 - diagP b.2) + shift (diagP b.2))
      simp only [map_add]; abel
    map_smul' := fun r a ↦ by
      change j₀ (s (r • a.1)) + (r • a.2 - diagP (r • a.2)) + shift (diagP (r • a.2)) =
        r • (j₀ (s a.1) + (a.2 - diagP a.2) + shift (diagP a.2))
      simp only [map_smul, smul_add, smul_sub] }⟩⟩

/-- Over a commutative ring `T`, every module `M : Type u` with
`HasProjectiveDimensionLE (ModuleCat.of T M) (d + 1)` admits an exact resolution of length `d + 1`
by free modules `I j →₀ T` (`0 ≤ j ≤ d + 1`), written uniformly as a chain `(I j →₀ T)_{j : ℕ}`
with `I (d + 2 + k)` empty. -/
private theorem exists_free_resolution_of_hasProjectiveDimensionLE :
    ∀ (d : ℕ) {M : Type u} [AddCommGroup M] [Module T M],
      HasProjectiveDimensionLE (ModuleCat.of T M) (d + 1) →
      ∃ (I : ℕ → Type u) (dMap : ∀ j : ℕ, (I (j + 1) →₀ T) →ₗ[T] (I j →₀ T))
        (ε : (I 0 →₀ T) →ₗ[T] M),
        (∀ k : ℕ, IsEmpty (I (d + 2 + k))) ∧
        Function.Surjective ε ∧
        Function.Exact (dMap 0) ε ∧
        (∀ j : ℕ, Function.Exact (dMap (j + 1)) (dMap j)) := by
  intro d
  induction d with
  | zero =>
    intro M _ _ hM
    let π : (M →₀ T) →ₗ[T] M := Finsupp.linearCombination T _root_.id
    have hπ : Function.Surjective π := Finsupp.linearCombination_surjective T Function.surjective_id
    have hK_pd0 : HasProjectiveDimensionLE (ModuleCat.of T (LinearMap.ker π)) 0 :=
      (π.hasProjectiveDimensionLE_succ_iff_ker hπ 0).mp hM
    have _ : Projective (ModuleCat.of T (LinearMap.ker π)) :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mpr hK_pd0
    have _ : Module.Projective T (LinearMap.ker π) :=
      ModuleCat.projective_of_module_projective (ModuleCat.of T (LinearMap.ker π))
    obtain ⟨idx, ⟨eStab⟩⟩ :=
      exists_free_stabilization_of_projective (T := T) (P := LinearMap.ker π)
    let eSwap : ((M ⊕ idx) →₀ T) ≃ₗ[T] (M →₀ T) × (idx →₀ T) :=
      Finsupp.sumFinsuppLEquivProdFinsupp T
    let ε : ((M ⊕ idx) →₀ T) →ₗ[T] M :=
      π.comp ((LinearMap.fst T (M →₀ T) (idx →₀ T)).comp eSwap.toLinearMap)
    let inclK : (LinearMap.ker π × (idx →₀ T)) →ₗ[T] (M →₀ T) × (idx →₀ T) :=
      LinearMap.prod ((LinearMap.ker π).subtype.comp (LinearMap.fst T _ _))
        (LinearMap.snd T _ _)
    let d₀ : (idx →₀ T) →ₗ[T] ((M ⊕ idx) →₀ T) :=
      eSwap.symm.toLinearMap.comp (inclK.comp eStab.symm.toLinearMap)
    let I : ℕ → Type u
      | 0 => M ⊕ idx
      | 1 => idx
      | _ + 2 => PEmpty.{u + 1}
    let dMap : ∀ j : ℕ, (I (j + 1) →₀ T) →ₗ[T] (I j →₀ T)
      | 0 => d₀
      | _ + 1 => 0
    refine ⟨I, dMap, ε, fun k ↦ ?_, fun m ↦ ?_, fun x ↦ ?_, fun j ↦ ?_⟩
    · have hk : 0 + 2 + k = k + 2 := by omega
      rw [hk]; dsimp only [I]; infer_instance
    · obtain ⟨m₀, hm₀⟩ := hπ m
      exact ⟨eSwap.symm (m₀, 0), by simp [ε, hm₀]⟩
    · obtain ⟨⟨m₀, u₀⟩, rfl⟩ := eSwap.symm.surjective x
      refine ⟨fun hm₀ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
      · have hm₀' : m₀ ∈ LinearMap.ker π := by simpa [ε] using hm₀
        refine ⟨eStab (⟨m₀, hm₀'⟩, u₀), ?_⟩
        simp [dMap, d₀, inclK, eStab.symm_apply_apply]
      · have h1 := congrArg eSwap hw.symm
        simp only [dMap, d₀, inclK, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply, LinearMap.prod_apply] at h1
        have hm₀_eq : m₀ = ((eStab.symm w).1 : M →₀ T) := congrArg Prod.fst h1
        change ε (eSwap.symm (m₀, u₀)) = 0
        simp only [ε, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply, LinearMap.fst_apply]
        rw [hm₀_eq]
        exact (eStab.symm w).1.property
    · cases j with
      | zero =>
        intro w
        refine ⟨fun hw ↦ ⟨0, ?_⟩, fun ⟨z, hz⟩ ↦ ?_⟩
        · have hw' : eSwap (d₀ w) = 0 := by rw [show d₀ w = 0 from hw, map_zero]
          have hfst : ((eStab.symm w).1 : M →₀ T) = 0 := by
            have := congrArg Prod.fst hw'
            simpa [d₀, inclK] using this
          have hsnd : (eStab.symm w).2 = 0 := by
            have := congrArg Prod.snd hw'
            simpa [d₀, inclK] using this
          have hw0 : eStab.symm w = 0 := Prod.ext (Subtype.ext hfst) hsnd
          have hw_zero : w = 0 := eStab.symm.injective (hw0.trans (map_zero _).symm)
          rw [hw_zero]; exact map_zero _
        · rw [← hz]
          change d₀ ((0 : (PEmpty.{u + 1} →₀ T) →ₗ[T] (idx →₀ T)) z) = 0
          rw [LinearMap.zero_apply, map_zero]
      | succ k =>
        intro z
        have hsub : Subsingleton (I (k + 1 + 1) →₀ T) := by
          have : IsEmpty (I (k + 2)) := by dsimp only [I]; infer_instance
          exact Finsupp.instSubsingleton
        exact ⟨fun _ ↦ ⟨0, @Subsingleton.elim _ hsub _ _⟩, fun _ ↦ rfl⟩
  | succ d ih =>
    intro M _ _ hM
    let π : (M →₀ T) →ₗ[T] M := Finsupp.linearCombination T _root_.id
    have hπ : Function.Surjective π := Finsupp.linearCombination_surjective T Function.surjective_id
    have hK_pd : HasProjectiveDimensionLE (ModuleCat.of T (LinearMap.ker π)) (d + 1) :=
      (π.hasProjectiveDimensionLE_succ_iff_ker hπ (d + 1)).mp hM
    obtain ⟨I', d', ε', hEmpty', hε', hEx0', hEx'⟩ := ih hK_pd
    let I : ℕ → Type u
      | 0 => M
      | j + 1 => I' j
    let dMap : ∀ j : ℕ, (I (j + 1) →₀ T) →ₗ[T] (I j →₀ T)
      | 0 => (LinearMap.ker π).subtype.comp ε'
      | j + 1 => d' j
    refine ⟨I, dMap, π, fun k ↦ ?_, hπ, fun x ↦ ?_, fun j ↦ ?_⟩
    · have hk : d + 1 + 2 + k = (d + 2 + k) + 1 := by omega
      rw [hk]; exact hEmpty' k
    · refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
      · obtain ⟨y, hy⟩ := hε' ⟨x, hx⟩
        exact ⟨y, congrArg Subtype.val hy⟩
      · rw [← hy]
        exact (ε' y).property
    · cases j with
      | zero =>
        intro y
        refine ⟨fun hy ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
        · have hy' : ε' y = 0 := (LinearMap.ker π).injective_subtype hy
          exact (hEx0' y).mp hy'
        · change (LinearMap.ker π).subtype (ε' y) = 0
          rw [(hEx0' y).mpr ⟨z, hz⟩, map_zero]
      | succ j => exact hEx' j

/-- Over a commutative Noetherian ring `T`, for any submodule `W ≤ (γ →₀ T)` inside
`LinearMap.range g` (`g : (β →₀ T) →ₗ[T] (γ →₀ T)`), if `Sβ, Sγ` satisfy
`∀ w ∈ W, w ∈ supported Sγ → ∃ b ∈ supported Sβ, g b = w`, then for any countable `A : Set γ`
there exists a countable `B : Set β` such that every `z ∈ W ∩ supported (Sγ ∪ A)` is `g b` for
some `b ∈ supported (Sβ ∪ B)`. -/
private lemma exists_countable_basis_lift_of_noetherian [IsNoetherianRing T]
    {β γ : Type u} (g : (β →₀ T) →ₗ[T] (γ →₀ T)) (W : Submodule T (γ →₀ T))
    (hW : W ≤ LinearMap.range g) (Sβ : Set β) (Sγ : Set γ)
    (hS : ∀ w ∈ W, w ∈ Finsupp.supported T T Sγ → ∃ b ∈ Finsupp.supported T T Sβ, g b = w)
    {A : Set γ} (hA : A.Countable) :
    ∃ B : Set β, B.Countable ∧
      ∀ z ∈ W, z ∈ Finsupp.supported T T (Sγ ∪ A) →
        ∃ b ∈ Finsupp.supported T T (Sβ ∪ B), g b = z := by
  classical
  let D : Set γ := A \ Sγ
  have hD : D.Countable := hA.mono Set.sdiff_subset
  have hunion : Sγ ∪ A = Sγ ∪ D := Set.union_sdiff_self.symm
  let qD : (γ →₀ T) →ₗ[T] (↥D →₀ T) := Finsupp.lsubtypeDomain D
  have hqD_zero {w : γ →₀ T} (hw : w ∈ Finsupp.supported T T (Sγ ∪ D)) (hq : qD w = 0) :
      w ∈ Finsupp.supported T T Sγ := by
    intro c hc
    rcases hw hc with hcS | hcD
    · exact hcS
    · exfalso
      have hval : qD w ⟨c, hcD⟩ = w c := rfl
      rw [hq] at hval
      exact (Finsupp.mem_support_iff.mp hc) hval.symm
  let U : Submodule T (γ →₀ T) := W ⊓ Finsupp.supported T T (Sγ ∪ D)
  let qU : U →ₗ[T] (↥D →₀ T) := qD.comp U.subtype
  have hfin : ∀ F : Finset D,
      ∃ Y_F : Finset U, ∀ u : U, qU u ∈ Finsupp.supported T T (F : Set D) →
        ∃ y ∈ Submodule.span T (Y_F : Set U), qU y = qU u := by
    intro F
    let inclF : (↥F →₀ T) →ₗ[T] (↥D →₀ T) := Finsupp.lmapDomain T T Subtype.val
    let N : Submodule T (↥F →₀ T) := (LinearMap.range qU).comap inclF
    have _ : IsNoetherian T (↥F →₀ T) := inferInstance
    obtain ⟨G, hG⟩ := IsNoetherian.noetherian N
    have hex_lift : ∀ x ∈ G, ∃ u : U, qU u = inclF x := fun x hx ↦ by
      have hxN : x ∈ N := hG ▸ Submodule.subset_span hx
      exact hxN
    choose liftU hliftU using hex_lift
    let Y_F : Finset U := G.attach.image fun x ↦ liftU x.val x.property
    refine ⟨Y_F, fun u hqu ↦ ?_⟩
    let w₀ : ↥F →₀ T := Finsupp.lsubtypeDomain (R := T) (F : Set D) (qU u)
    have hw₀ : inclF w₀ = qU u := by
      ext d
      by_cases hdF : d ∈ (F : Set D)
      · change (w₀.mapDomain Subtype.val) d = qU u d
        have hd_eq : d = (⟨d, hdF⟩ : ↥F).val := rfl
        rw [hd_eq, Finsupp.mapDomain_apply_of_injective Subtype.val_injective w₀ ⟨d, hdF⟩]
        rfl
      · have h1 : (inclF w₀) d = 0 := by
          by_contra hne
          have hmem := Finsupp.mapDomain_support (f := (Subtype.val : ↥F → D)) (s := w₀)
            (Finsupp.mem_support_iff.mpr hne)
          rcases Finset.mem_image.mp hmem with ⟨c, _, rfl⟩
          exact hdF c.property
        have h2 : qU u d = 0 := by
          by_contra hne
          exact hdF (hqu (Finsupp.mem_support_iff.mpr hne))
        rw [h1, h2]
    have hw₀N : w₀ ∈ N := ⟨u, hw₀.symm⟩
    rw [← hG] at hw₀N
    suffices hspan : ∀ w ∈ Submodule.span T (G : Set (↥F →₀ T)),
        ∃ y ∈ Submodule.span T (Y_F : Set U), qU y = inclF w by
      obtain ⟨y, hy, hqy⟩ := hspan w₀ hw₀N
      exact ⟨y, hy, hqy.trans hw₀⟩
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · intro x hx
      refine ⟨liftU x hx, Submodule.subset_span ?_, hliftU x hx⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)
    · exact ⟨0, Submodule.zero_mem _, by simp⟩
    · rintro x₁ x₂ _ _ ⟨y₁, hy₁, hq₁⟩ ⟨y₂, hy₂, hq₂⟩
      exact ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, by rw [map_add, map_add, hq₁, hq₂]⟩
    · rintro r x₁ _ ⟨y₁, hy₁, hq₁⟩
      exact ⟨r • y₁, Submodule.smul_mem _ r hy₁, by rw [map_smul, map_smul, hq₁]⟩
  choose YF hYF using hfin
  have _ : Countable D := hD.to_subtype
  let YU : Set U := ⋃ F : Finset D, (YF F : Set U)
  have _ : Countable YU := (Set.countable_iUnion fun F ↦ (YF F).countable_toSet).to_subtype
  have hex_b : ∀ u : YU, ∃ b : β →₀ T, g b = u.val.val := fun u ↦ hW u.val.property.1
  choose liftB hliftB using hex_b
  let B : Set β := ⋃ u : YU, (liftB u).support
  have hB_cnt : B.Countable := Set.countable_iUnion fun u ↦ (liftB u).support.countable_toSet
  have hspan_lift : ∀ yU ∈ Submodule.span T YU, ∃ b ∈ Finsupp.supported T T B, g b = yU.val := by
    intro yU hyU
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hyU
    · intro u hu
      refine ⟨liftB ⟨u, hu⟩, ?_, hliftB ⟨u, hu⟩⟩
      exact (Finsupp.mem_supported T _).mpr
        (Set.subset_iUnion (fun x : YU ↦ ((liftB x).support : Set β)) ⟨u, hu⟩)
    · exact ⟨0, Submodule.zero_mem _, map_zero g⟩
    · rintro u₁ u₂ _ _ ⟨b₁, hb₁, hg₁⟩ ⟨b₂, hb₂, hg₂⟩
      exact ⟨b₁ + b₂, Submodule.add_mem _ hb₁ hb₂, by rw [map_add, hg₁, hg₂]; rfl⟩
    · rintro r u₁ _ ⟨b₁, hb₁, hg₁⟩
      exact ⟨r • b₁, Submodule.smul_mem _ r hb₁, by rw [map_smul, hg₁]; rfl⟩
  refine ⟨B, hB_cnt, fun z hzW hz_supp ↦ ?_⟩
  rw [hunion] at hz_supp
  let u : U := ⟨z, hzW, hz_supp⟩
  let Fu : Finset D := (qU u).support
  obtain ⟨yU, hyU_span, hqy⟩ := hYF Fu u (fun _ ha ↦ ha)
  have hyU_mem : yU ∈ Submodule.span T YU :=
    Submodule.span_mono (Set.subset_iUnion (fun F : Finset D ↦ (YF F : Set U)) Fu) hyU_span
  obtain ⟨b₁, hb₁, hgb₁⟩ := hspan_lift yU hyU_mem
  have hyz_Sγ : yU.val - z ∈ Finsupp.supported T T Sγ :=
    hqD_zero (Submodule.sub_mem _ yU.property.2 hz_supp) (by rw [map_sub, sub_eq_zero]; exact hqy)
  obtain ⟨b₀, hb₀, hgb₀⟩ := hS (yU.val - z) (W.sub_mem yU.property.1 hzW) hyz_Sγ
  refine ⟨b₁ - b₀, Submodule.sub_mem _
    (Finsupp.supported_mono Set.subset_union_right hb₁)
    (Finsupp.supported_mono Set.subset_union_left hb₀), ?_⟩
  rw [map_sub, hgb₁, hgb₀, sub_sub_cancel]

/-- Admissible basis-subset tuples for an exact free resolution
`... → (I 1 →₀ T) →^{dMap 0} (I 0 →₀ T) →^ε M → 0`. -/
private structure IsExactBasisSubcomplex
    {M : Type u} [AddCommGroup M] [Module T M]
    {I : ℕ → Type u} (dMap : ∀ j : ℕ, (I (j + 1) →₀ T) →ₗ[T] (I j →₀ T))
    (ε : (I 0 →₀ T) →ₗ[T] M) (S : ∀ j : ℕ, Set (I j)) : Prop where
  subcomplex : ∀ j : ℕ, ∀ x ∈ Finsupp.supported T T (S (j + 1)),
    dMap j x ∈ Finsupp.supported T T (S j)
  ker_zero : ∀ x ∈ LinearMap.ker ε, x ∈ Finsupp.supported T T (S 0) →
    ∃ y ∈ Finsupp.supported T T (S 1), dMap 0 y = x
  img_exact : ∀ j : ℕ, ∀ x ∈ LinearMap.range (dMap j), x ∈ Finsupp.supported T T (S j) →
    ∃ y ∈ Finsupp.supported T T (S (j + 1)), dMap j y = x

/-- Extending an `IsExactBasisSubcomplex` `S₀` past a single element `i₀ : I 0` by adding at most
countably many basis elements at each degree `j`. -/
private lemma exists_countable_exact_subcomplex_extension [IsNoetherianRing T]
    {M : Type u} [AddCommGroup M] [Module T M]
    {I : ℕ → Type u} (dMap : ∀ j : ℕ, (I (j + 1) →₀ T) →ₗ[T] (I j →₀ T))
    (ε : (I 0 →₀ T) →ₗ[T] M)
    (hEx0 : Function.Exact (dMap 0) ε)
    (S₀ : ∀ j : ℕ, Set (I j)) (hS₀ : IsExactBasisSubcomplex dMap ε S₀) (i₀ : I 0) :
    ∃ D : ∀ j : ℕ, Set (I j),
      (∀ j : ℕ, (D j).Countable) ∧
      i₀ ∈ S₀ 0 ∪ D 0 ∧
      IsExactBasisSubcomplex dMap ε (fun j ↦ S₀ j ∪ D j) := by
  classical
  have hker_le : LinearMap.ker ε ≤ LinearMap.range (dMap 0) := fun x hx ↦ (hEx0 x).mp hx
  have stepClosure : ∀ A : ∀ j : ℕ, { s : Set (I j) // s.Countable },
      ∃ B : ∀ j : ℕ, { s : Set (I j) // s.Countable },
        (∀ j : ℕ, (A j).val ⊆ (B j).val) ∧
        (∀ j : ℕ, ∀ a ∈ (A (j + 1)).val,
          ((dMap j (Finsupp.single a 1)).support : Set (I j)) ⊆ (B j).val) ∧
        (∀ x ∈ LinearMap.ker ε, x ∈ Finsupp.supported T T (S₀ 0 ∪ (A 0).val) →
          ∃ y ∈ Finsupp.supported T T (S₀ 1 ∪ (B 1).val), dMap 0 y = x) ∧
        (∀ j : ℕ, ∀ x ∈ LinearMap.range (dMap j), x ∈ Finsupp.supported T T (S₀ j ∪ (A j).val) →
          ∃ y ∈ Finsupp.supported T T (S₀ (j + 1) ∪ (B (j + 1)).val), dMap j y = x) := by
    intro A
    obtain ⟨Bker, hBker_cnt, hBker⟩ := exists_countable_basis_lift_of_noetherian
      (dMap 0) (LinearMap.ker ε) hker_le (S₀ 1) (S₀ 0) hS₀.ker_zero (A 0).property
    have hex_img : ∀ j : ℕ, ∃ Bimg : Set (I (j + 1)), Bimg.Countable ∧
        ∀ x ∈ LinearMap.range (dMap j), x ∈ Finsupp.supported T T (S₀ j ∪ (A j).val) →
          ∃ y ∈ Finsupp.supported T T (S₀ (j + 1) ∪ Bimg), dMap j y = x := fun j ↦
      exists_countable_basis_lift_of_noetherian (dMap j) (LinearMap.range (dMap j)) le_rfl
        (S₀ (j + 1)) (S₀ j) (hS₀.img_exact j) (A j).property
    choose Bimg hBimg_cnt hBimg using hex_img
    let Bfwd (j : ℕ) : Set (I j) :=
      ⋃ a : (A (j + 1)).val, ((dMap j (Finsupp.single a.val 1)).support : Set (I j))
    have hBfwd_cnt (j : ℕ) : (Bfwd j).Countable := by
      have _ : Countable (A (j + 1)).val := (A (j + 1)).property.to_subtype
      exact Set.countable_iUnion fun a ↦ (dMap j (Finsupp.single a.val 1)).support.countable_toSet
    let B : ∀ j : ℕ, { s : Set (I j) // s.Countable }
      | 0 => ⟨(A 0).val ∪ Bfwd 0, (A 0).property.union (hBfwd_cnt 0)⟩
      | 1 => ⟨(A 1).val ∪ Bfwd 1 ∪ Bker ∪ Bimg 0,
          (((A 1).property.union (hBfwd_cnt 1)).union hBker_cnt).union (hBimg_cnt 0)⟩
      | j + 2 => ⟨(A (j + 2)).val ∪ Bfwd (j + 2) ∪ Bimg (j + 1),
          ((A (j + 2)).property.union (hBfwd_cnt (j + 2))).union (hBimg_cnt (j + 1))⟩
    refine ⟨B, fun j ↦ ?_, fun j a ha ↦ ?_, fun x hx hsupp ↦ ?_, fun j x hx hsupp ↦ ?_⟩
    · cases j with
      | zero => exact Set.subset_union_left
      | succ j =>
        cases j with
        | zero =>
          exact Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
        | succ k => exact Set.subset_union_left.trans Set.subset_union_left
    · have hsub_fwd : ((dMap j (Finsupp.single a 1)).support : Set (I j)) ⊆ Bfwd j :=
        Set.subset_iUnion
          (fun x : (A (j +
              1)).val ↦ ((dMap j (Finsupp.single x.val 1)).support : Set (I j))) ⟨a, ha⟩
      cases j with
      | zero => exact hsub_fwd.trans Set.subset_union_right
      | succ j =>
        cases j with
        | zero =>
          exact hsub_fwd.trans (Set.subset_union_right.trans
            (Set.subset_union_left.trans Set.subset_union_left))
        | succ k =>
          exact hsub_fwd.trans (Set.subset_union_right.trans Set.subset_union_left)
    · obtain ⟨y, hy, hgy⟩ := hBker x hx hsupp
      refine ⟨y, Finsupp.supported_mono (Set.union_subset_union_right _ ?_) hy, hgy⟩
      exact Set.subset_union_right.trans Set.subset_union_left
    · obtain ⟨y, hy, hgy⟩ := hBimg j x hx hsupp
      refine ⟨y, Finsupp.supported_mono (Set.union_subset_union_right _ ?_) hy, hgy⟩
      cases j <;> exact Set.subset_union_right
  choose nextB hnext_sub hnext_fwd hnext_ker hnext_img using stepClosure
  let A₀ : ∀ j : ℕ, { s : Set (I j) // s.Countable }
    | 0 => ⟨{i₀}, Set.countable_singleton i₀⟩
    | _ + 1 => ⟨∅, Set.countable_empty⟩
  let seq : ℕ → ∀ j : ℕ, { s : Set (I j) // s.Countable } :=
    fun n ↦ Nat.recOn n A₀ (fun _ cur ↦ nextB cur)
  have hseq_mono {m n : ℕ} (hmn : m ≤ n) (j : ℕ) : (seq m j).val ⊆ (seq n j).val := by
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact ih.trans (hnext_sub (seq k) j)
  let D (j : ℕ) : Set (I j) := ⋃ n : ℕ, (seq n j).val
  have hD_cnt (j : ℕ) : (D j).Countable := Set.countable_iUnion fun n ↦ (seq n j).property
  have hi₀_mem : i₀ ∈ S₀ 0 ∪ D 0 :=
    Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨0, Set.mem_singleton i₀⟩)
  have hsupp_stage (j : ℕ) {x : I j →₀ T} (hx : x ∈ Finsupp.supported T T (S₀ j ∪ D j)) :
      ∃ n : ℕ, x ∈ Finsupp.supported T T (S₀ j ∪ (seq n j).val) := by
    have hfin : ∀ c ∈ x.support, ∃ n : ℕ, c ∈ S₀ j ∪ (seq n j).val := fun c hc ↦ by
      rcases hx hc with hcS | hcD
      · exact ⟨0, Or.inl hcS⟩
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hcD
        exact ⟨n, Or.inr hn⟩
    choose fn hfn using hfin
    refine ⟨x.support.attach.sup fun c ↦ fn c.val c.property, fun c hc ↦ ?_⟩
    rcases hfn c hc with hcS | hc_seq
    · exact Or.inl hcS
    · refine Or.inr (hseq_mono ?_ j hc_seq)
      exact Finset.le_sup (f := fun c : {c // c ∈ x.support} ↦ fn c.val c.property)
        (Finset.mem_attach _ ⟨c, hc⟩)
  refine ⟨D, hD_cnt, hi₀_mem, { subcomplex := ?_, ker_zero := ?_, img_exact := ?_ }⟩
  · intro j x hx
    have hsum : x = ∑ a ∈ x.support, x a • Finsupp.single a (1 : T) := by
      conv_lhs => rw [← Finsupp.sum_single x]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finsupp.smul_single_one]
    rw [hsum, map_sum]
    refine Submodule.sum_mem (Finsupp.supported T T (S₀ j ∪ D j)) fun a ha ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ (x a) ?_
    rcases hx ha with haS | haD
    · exact Finsupp.supported_mono Set.subset_union_left
        (hS₀.subcomplex j _ (Finsupp.single_mem_supported T 1 haS))
    · obtain ⟨n, han⟩ := Set.mem_iUnion.mp haD
      refine (Finsupp.mem_supported T _).mpr ((hnext_fwd (seq n) j a han).trans ?_)
      exact (Set.subset_iUnion (fun m : ℕ ↦ (seq m j).val) (n + 1)).trans Set.subset_union_right
  · intro x hx hsupp
    obtain ⟨n, hn⟩ := hsupp_stage 0 hsupp
    obtain ⟨y, hy, hdy⟩ := hnext_ker (seq n) x hx hn
    exact ⟨y, Finsupp.supported_mono
      (Set.union_subset_union_right _ (Set.subset_iUnion (fun m : ℕ ↦ (seq m 1).val) (n + 1))) hy,
      hdy⟩
  · intro j x hx hsupp
    obtain ⟨n, hn⟩ := hsupp_stage j hsupp
    obtain ⟨y, hy, hdy⟩ := hnext_img (seq n) j x hx hn
    exact ⟨y, Finsupp.supported_mono
      (Set.union_subset_union_right _
        (Set.subset_iUnion (fun m : ℕ ↦ (seq m (j + 1)).val) (n + 1))) hy, hdy⟩

/-- Given nested admissible basis-subset tuples `S₀ ⊆ S₁` for an exact free resolution of `M`, the
successive submodule quotient `F₁ ⧸ F₀` (where `F_i = Submodule.map ε (supported (S_i 0))`) admits
an exact free resolution indexed by the relative basis sets `J j = ↥(S₁ j \ S₀ j)`. -/
private lemma exists_rel_free_resolution_of_subcomplex_pair
    {M : Type u} [AddCommGroup M] [Module T M]
    {I : ℕ → Type u} (dMap : ∀ j : ℕ, (I (j + 1) →₀ T) →ₗ[T] (I j →₀ T))
    (ε : (I 0 →₀ T) →ₗ[T] M)
    (hEx0 : Function.Exact (dMap 0) ε)
    (hEx : ∀ j : ℕ, Function.Exact (dMap (j + 1)) (dMap j))
    (S₀ S₁ : ∀ j : ℕ, Set (I j))
    (hsub : ∀ j : ℕ, S₀ j ⊆ S₁ j)
    (hS₀ : IsExactBasisSubcomplex dMap ε S₀)
    (hS₁ : IsExactBasisSubcomplex dMap ε S₁)
    (F₀ F₁ : Submodule T M)
    (hF₀ : F₀ = (Finsupp.supported T T (S₀ 0)).map ε)
    (hF₁ : F₁ = (Finsupp.supported T T (S₁ 0)).map ε) :
    ∃ (dRel : ∀ j : ℕ, (↥(S₁ (j + 1) \ S₀ (j + 1)) →₀ T) →ₗ[T] (↥(S₁ j \ S₀ j) →₀ T))
      (εRel : (↥(S₁ 0 \ S₀ 0) →₀ T) →ₗ[T] (F₁ ⧸ F₀.comap F₁.subtype)),
      Function.Surjective εRel ∧
      Function.Exact (dRel 0) εRel ∧
      (∀ j : ℕ, Function.Exact (dRel (j + 1)) (dRel j)) := by
  classical
  let incl (j : ℕ) : (↥(S₁ j \ S₀ j) →₀ T) →ₗ[T] (I j →₀ T) :=
    Finsupp.lmapDomain T T Subtype.val
  let proj (j : ℕ) : (I j →₀ T) →ₗ[T] (↥(S₁ j \ S₀ j) →₀ T) :=
    Finsupp.lsubtypeDomain (S₁ j \ S₀ j)
  have hincl_supp (j : ℕ) (z : ↥(S₁ j \ S₀ j) →₀ T) :
      incl j z ∈ Finsupp.supported T T (S₁ j) := by
    intro c hc
    have hmem := Finsupp.mapDomain_support (f := (Subtype.val : ↥(S₁ j \ S₀ j) → I j)) (s := z) hc
    rcases Finset.mem_image.mp hmem with ⟨a, _, rfl⟩
    exact a.property.1
  have hproj_incl (j : ℕ) (z : ↥(S₁ j \ S₀ j) →₀ T) : proj j (incl j z) = z := by
    ext a
    exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective z a
  have hproj_eq_zero_iff (j : ℕ) {x : I j →₀ T} (hx₁ : x ∈ Finsupp.supported T T (S₁ j)) :
      proj j x = 0 ↔ x ∈ Finsupp.supported T T (S₀ j) := by
    refine ⟨fun hp c hc ↦ ?_, fun hx₀ ↦ ?_⟩
    · by_contra hc₀
      have hcBA : c ∈ S₁ j \ S₀ j := ⟨hx₁ hc, hc₀⟩
      have hval : proj j x ⟨c, hcBA⟩ = x c := rfl
      rw [hp] at hval
      exact (Finsupp.mem_support_iff.mp hc) hval.symm
    · ext ⟨c, _, hc₀⟩
      change x c = 0
      by_contra hxc
      exact hc₀ (hx₀ (Finsupp.mem_support_iff.mpr hxc))
  have hincl_proj_diff (j : ℕ) {x : I j →₀ T} (hx₁ : x ∈ Finsupp.supported T T (S₁ j)) :
      x - incl j (proj j x) ∈ Finsupp.supported T T (S₀ j) := by
    rw [← hproj_eq_zero_iff j (Submodule.sub_mem _ hx₁ (hincl_supp j (proj j x))),
      map_sub, hproj_incl, sub_self]
  let dRel (j : ℕ) : (↥(S₁ (j + 1) \ S₀ (j + 1)) →₀ T) →ₗ[T] (↥(S₁ j \ S₀ j) →₀ T) :=
    (proj j).comp ((dMap j).comp (incl (j + 1)))
  have hdRel_proj (j : ℕ) {y : I (j + 1) →₀ T} (hy₁ : y ∈ Finsupp.supported T T (S₁ (j + 1))) :
      dRel j (proj (j + 1) y) = proj j (dMap j y) := by
    have hd_diff : dMap j y - dMap j (incl (j + 1) (proj (j + 1) y)) ∈
        Finsupp.supported T T (S₀ j) := by
      rw [← map_sub]; exact hS₀.subcomplex j _ (hincl_proj_diff (j + 1) hy₁)
    have hp0 : proj j (dMap j y - dMap j (incl (j + 1) (proj (j + 1) y))) = 0 :=
      (hproj_eq_zero_iff j (Submodule.sub_mem _ (hS₁.subcomplex j y hy₁)
        (hS₁.subcomplex j _ (hincl_supp (j + 1) _)))).mpr hd_diff
    rw [map_sub] at hp0
    exact (sub_eq_zero.mp hp0).symm
  have hε_incl (z : ↥(S₁ 0 \ S₀ 0) →₀ T) : ε (incl 0 z) ∈ F₁ := by
    rw [hF₁]; exact ⟨incl 0 z, hincl_supp 0 z, rfl⟩
  let εRel : (↥(S₁ 0 \ S₀ 0) →₀ T) →ₗ[T] (F₁ ⧸ F₀.comap F₁.subtype) :=
    (Submodule.mkQ (F₀.comap F₁.subtype)).comp ((ε.comp (incl 0)).codRestrict F₁ hε_incl)
  refine ⟨dRel, εRel, ?_, fun z ↦ ?_, fun j z ↦ ?_⟩
  · rintro ⟨⟨m, hm₁⟩⟩
    obtain ⟨x, hx₁, rfl⟩ : m ∈ (Finsupp.supported T T (S₁ 0)).map ε := hF₁ ▸ hm₁
    refine ⟨proj 0 x, ?_⟩
    change Submodule.Quotient.mk (p := F₀.comap F₁.subtype)
        (⟨ε (incl 0 (proj 0 x)), hε_incl (proj 0 x)⟩ : F₁) =
      Submodule.Quotient.mk (p := F₀.comap F₁.subtype) (⟨ε x, hm₁⟩ : F₁)
    rw [Submodule.Quotient.eq]
    change ε (incl 0 (proj 0 x)) - ε x ∈ F₀
    rw [← map_sub, hF₀]
    refine ⟨incl 0 (proj 0 x) - x, ?_, rfl⟩
    rw [show incl 0 (proj 0 x) - x = -(x - incl 0 (proj 0 x)) by abel]
    exact Submodule.neg_mem _ (hincl_proj_diff 0 hx₁)
  · refine ⟨fun hz ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · have hεz : ε (incl 0 z) ∈ (Finsupp.supported T T (S₀ 0)).map ε :=
        hF₀ ▸ (Submodule.Quotient.mk_eq_zero (F₀.comap F₁.subtype)).mp hz
      obtain ⟨x₀, hx₀, hεx₀⟩ := hεz
      have hx₀₁ : x₀ ∈ Finsupp.supported T T (S₁ 0) := Finsupp.supported_mono (hsub 0) hx₀
      obtain ⟨y, hy₁, hdy⟩ := hS₁.ker_zero (incl 0 z - x₀)
        (by rw [LinearMap.mem_ker, map_sub, hεx₀, sub_self])
        (Submodule.sub_mem _ (hincl_supp 0 z) hx₀₁)
      exact ⟨proj 1 y, by
        rw [hdRel_proj 0 hy₁, hdy, map_sub, hproj_incl, (hproj_eq_zero_iff 0 hx₀₁).mpr hx₀,
          sub_zero]⟩
    · rw [← hw]
      change Submodule.Quotient.mk (p := F₀.comap F₁.subtype)
          (⟨ε (incl 0 (dRel 0 w)), hε_incl (dRel 0 w)⟩ : F₁) = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, hF₀]
      have hdiff0 := hincl_proj_diff 0 (hS₁.subcomplex 0 _ (hincl_supp 1 w))
      refine ⟨-(dMap 0 (incl 1 w) - incl 0 (proj 0 (dMap 0 (incl 1 w)))),
        Submodule.neg_mem _ hdiff0, ?_⟩
      rw [map_neg, map_sub, (hEx0 _).mpr ⟨incl 1 w, rfl⟩, zero_sub, neg_neg]; rfl
  · refine ⟨fun hz ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · have hdz₀ : dMap j (incl (j + 1) z) ∈ Finsupp.supported T T (S₀ j) :=
        (hproj_eq_zero_iff j (hS₁.subcomplex j _ (hincl_supp (j + 1) z))).mp hz
      obtain ⟨x₀, hx₀, hdx₀⟩ := hS₀.img_exact j (dMap j (incl (j + 1) z))
        ⟨incl (j + 1) z, rfl⟩ hdz₀
      have hx₀₁ : x₀ ∈ Finsupp.supported T T (S₁ (j + 1)) :=
        Finsupp.supported_mono (hsub (j + 1)) hx₀
      obtain ⟨y, hy₁, hdy⟩ := hS₁.img_exact (j + 1) (incl (j + 1) z - x₀)
        ((hEx j _).mp (by rw [map_sub, hdx₀, sub_self]))
        (Submodule.sub_mem _ (hincl_supp (j + 1) z) hx₀₁)
      exact ⟨proj (j + 2) y, by
        rw [hdRel_proj (j + 1) hy₁, hdy, map_sub, hproj_incl,
          (hproj_eq_zero_iff (j + 1) hx₀₁).mpr hx₀, sub_zero]⟩
    · rw [← hw]
      change proj j (dMap j (incl (j + 1) (proj (j + 1) (dMap (j + 1) (incl (j + 2) w))))) = 0
      have hdiff0 := hincl_proj_diff (j + 1) (hS₁.subcomplex (j + 1) _ (hincl_supp (j + 2) w))
      have hmem₀ : dMap j (incl (j + 1) (proj (j + 1) (dMap (j + 1) (incl (j + 2) w)))) ∈
          Finsupp.supported T T (S₀ j) := by
        have hsub0 := hS₀.subcomplex j _ (Submodule.neg_mem _ hdiff0)
        rwa [map_neg, map_sub, (hEx j _).mpr ⟨incl (j + 2) w, rfl⟩, zero_sub, neg_neg] at hsub0
      exact (hproj_eq_zero_iff j (hS₁.subcomplex j _ (hincl_supp (j + 1) _))).mpr hmem₀

/-- **Countable Free-Resolution Eklof Dévissage**: over a commutative Noetherian ring `T`, if every
`T`-module `N` admitting an exact resolution of length `d + 1` by countably generated free
`T`-modules satisfies `HasProjectiveDimensionLE (ModuleCat.of T N) d`, then *every* `T`-module `M`
with `HasProjectiveDimensionLE (ModuleCat.of T M) (d + 1)` satisfies
`HasProjectiveDimensionLE (ModuleCat.of T M) d`. -/
theorem ModuleCat.hasProjectiveDimensionLE_of_countable_free_resolution [IsNoetherianRing T]
    {d : ℕ}
    (hcount : ∀ (N : Type u) [AddCommGroup N] [Module T N]
      (I : ℕ → Type u) [∀ j, Countable (I j)]
      (dMap : ∀ j : ℕ, (I (j + 1) →₀ T) →ₗ[T] (I j →₀ T))
      (ε : (I 0 →₀ T) →ₗ[T] N),
      (∀ k : ℕ, IsEmpty (I (d + 2 + k))) →
      Function.Surjective ε →
      Function.Exact (dMap 0) ε →
      (∀ j : ℕ, Function.Exact (dMap (j + 1)) (dMap j)) →
      HasProjectiveDimensionLE (ModuleCat.of T N) d)
    (M : Type u) [AddCommGroup M] [Module T M]
    (hM : HasProjectiveDimensionLE (ModuleCat.of T M) (d + 1)) :
    HasProjectiveDimensionLE (ModuleCat.of T M) d := by
  classical
  obtain ⟨I, dMap, ε, hEmpty, hε, hEx0, hEx⟩ :=
    exists_free_resolution_of_hasProjectiveDimensionLE (T := T) d hM
  by_cases hI0 : IsEmpty (I 0)
  · have _ : Subsingleton (I 0 →₀ T) := inferInstance
    have _ : Subsingleton M := hε.subsingleton
    have _ : Module.Projective T M := Module.Projective.of_equiv
      ({ toFun := 0, invFun := 0, left_inv := fun _ ↦ Subsingleton.elim _ _,
         right_inv := fun _ ↦ Subsingleton.elim _ _, map_add' := fun _ _ ↦ Subsingleton.elim _ _,
         map_smul' := fun _ _ ↦ Subsingleton.elim _ _ } : (PEmpty.{u + 1} →₀ T) ≃ₗ[T] M)
    have _ : Projective (ModuleCat.of T M) :=
      ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of T M)
    exact hasProjectiveDimensionLT_of_ge (ModuleCat.of T M) 1 (d + 1) (Nat.succ_le_succ d.zero_le)
  rw [not_isEmpty_iff] at hI0
  let κ : Ordinal.{u} := (#(I 0)).ord
  have ⟨enumI, henumI⟩ : ∃ enumI : κ.ToType → I 0, Function.Surjective enumI := by
    have hcard : #κ.ToType = #(I 0) := by rw [Cardinal.mk_toType, Cardinal.card_ord]
    exact ⟨(Cardinal.eq.mp hcard).some, (Cardinal.eq.mp hcard).some.surjective⟩
  let stepBasis (β : Ordinal.{u}) (hβ : β < κ) (S : ∀ j : ℕ, Set (I j))
      (hS : IsExactBasisSubcomplex dMap ε S) :
      { S' : ∀ j : ℕ, Set (I j) // (∀ j : ℕ, S j ⊆ S' j) ∧ (∀ j : ℕ, (S' j \ S j).Countable) ∧
        enumI (Ordinal.ToType.mk ⟨β, hβ⟩) ∈ S' 0 ∧ IsExactBasisSubcomplex dMap ε S' } := by
    let hex := exists_countable_exact_subcomplex_extension dMap ε hEx0 S hS
      (enumI (Ordinal.ToType.mk ⟨β, hβ⟩))
    refine ⟨fun j ↦ S j ∪ hex.choose j, fun _ ↦ Set.subset_union_left, fun j ↦ ?_,
      hex.choose_spec.2.1, hex.choose_spec.2.2⟩
    exact (hex.choose_spec.1 j).mono fun _ ⟨hxUD, hxS⟩ ↦ hxUD.resolve_left hxS
  let S (α : Ordinal.{u}) : ∀ j : ℕ, Set (I j) :=
    Ordinal.limitRecOn α (fun _ ↦ ∅)
      (fun β Sβ ↦ if hβ : β < κ then
        if hS : IsExactBasisSubcomplex dMap ε Sβ then (stepBasis β hβ Sβ hS).val else Sβ else Sβ)
      (fun α _ ih ↦ fun j ↦ ⋃ (β : Ordinal.{u}) (hβ : β < α), ih β hβ j)
  have hS_succ {β : Ordinal.{u}} (hβ : β < κ) (hSβ : IsExactBasisSubcomplex dMap ε (S β)) :
      S (β + 1) = (stepBasis β hβ (S β) hSβ).val := by
    dsimp only [S]; rw [Ordinal.limitRecOn_add_one]
    change (if h : β < κ then
      if hs : IsExactBasisSubcomplex dMap ε (S β) then (stepBasis β h (S β) hs).val
      else S β else S β) = _
    simp only [hβ, hSβ, dite_true]; rfl
  have hS_mono : Monotone S := fun α β hab j ↦ by
    induction β using Ordinal.limitRecOn generalizing α with
    | zero => rw [nonpos_iff_eq_zero.mp hab]
    | add_one β ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact Set.Subset.rfl
      · refine Set.Subset.trans (ih α (Order.le_of_lt_succ (Order.succ_eq_add_one β ▸ hlt))) ?_
        dsimp only [S]; rw [Ordinal.limitRecOn_add_one]
        split_ifs with h1 h2
        · exact (stepBasis β h1 (S β) h2).property.1 j
        · exact Set.Subset.rfl
        · exact Set.Subset.rfl
    | limit β hlim _ =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact Set.Subset.rfl
      · dsimp only [S]; rw [Ordinal.limitRecOn_limit _ _ _ _ hlim]
        exact Set.subset_iUnion₂ (s := fun γ (hγ : γ < β) ↦ S γ j) α hlt
  have hS0 (j : ℕ) : S 0 j = ∅ := by dsimp only [S]; rw [Ordinal.limitRecOn_zero]
  have hsupp_lim {α : Ordinal.{u}} (hlim : Order.IsSuccLimit α) (j : ℕ)
      {x : I j →₀ T} (hx : x ∈ Finsupp.supported T T (S α j)) :
      ∃ β < α, x ∈ Finsupp.supported T T (S β j) := by
    have hSlim : S α j = ⋃ β < α, S β j := by
      dsimp only [S]; rw [Ordinal.limitRecOn_limit _ _ _ _ hlim]
    rw [hSlim] at hx
    have hfin : ∀ c ∈ x.support, ∃ β : {β : Ordinal.{u} // β < α}, c ∈ S β.val j := fun c hc ↦
      ⟨⟨(Set.mem_iUnion₂.mp (hx hc)).choose, (Set.mem_iUnion₂.mp (hx hc)).choose_spec.1⟩,
        (Set.mem_iUnion₂.mp (hx hc)).choose_spec.2⟩
    choose fβ hfβ using hfin
    by_cases hsupp_emp : x.support = ∅
    · exact ⟨0, hlim.pos, by
        rw [Finsupp.mem_supported, hsupp_emp, Finset.coe_empty]; exact Set.empty_subset _⟩
    · obtain ⟨c₀, hc₀⟩ := Finset.ne_empty_iff_nonempty.mp hsupp_emp
      let β_max : {β : Ordinal.{u} // β < α} :=
        x.support.attach.sup' ⟨⟨c₀, hc₀⟩, Finset.mem_attach _ _⟩ fun c ↦ fβ c.val c.property
      refine ⟨β_max.val, β_max.property, fun c hc ↦ hS_mono (Subtype.coe_le_coe.mpr ?_) j
          (hfβ c hc)⟩
      exact Finset.le_sup' (f := fun c : {c // c ∈ x.support} ↦ fβ c.val c.property)
        (Finset.mem_attach _ ⟨c, hc⟩)
  have hS_exact (α : Ordinal.{u}) : α ≤ κ → IsExactBasisSubcomplex dMap ε (S α) := by
    induction α using Ordinal.limitRecOn with
    | zero =>
      intro _
      have hbot (j : ℕ) : Finsupp.supported T T (S 0 j) = ⊥ := by
        rw [hS0 j, Finsupp.supported_empty]
      refine { subcomplex := fun j x hx ↦ ?_, ker_zero := fun x _ hx ↦ ?_,
               img_exact := fun j x _ hx ↦ ?_ }
      · rw [hbot] at hx ⊢; rw [show x = 0 from hx, map_zero]; exact zero_mem _
      · rw [hbot] at hx; exact ⟨0, zero_mem _, by rw [show x = 0 from hx, map_zero]⟩
      · rw [hbot] at hx; exact ⟨0, zero_mem _, by rw [show x = 0 from hx, map_zero]⟩
    | add_one β ih =>
      intro hβ1
      have hβ : β < κ := (Order.succ_eq_add_one β ▸ Order.lt_succ β).trans_le hβ1
      exact hS_succ hβ (ih hβ.le) ▸ (stepBasis β hβ (S β) (ih hβ.le)).property.2.2.2
    | limit α hlim ih =>
      intro hα
      refine { subcomplex := fun j x hx ↦ ?_, ker_zero := fun x hx_ker hx ↦ ?_,
               img_exact := fun j x hx_rng hx ↦ ?_ }
      · obtain ⟨β, hβ, hxβ⟩ := hsupp_lim hlim (j + 1) hx
        exact Finsupp.supported_mono (hS_mono hβ.le j)
          ((ih β hβ (hβ.le.trans hα)).subcomplex j x hxβ)
      · obtain ⟨β, hβ, hxβ⟩ := hsupp_lim hlim 0 hx
        obtain ⟨y, hyβ, hdy⟩ := (ih β hβ (hβ.le.trans hα)).ker_zero x hx_ker hxβ
        exact ⟨y, Finsupp.supported_mono (hS_mono hβ.le 1) hyβ, hdy⟩
      · obtain ⟨β, hβ, hxβ⟩ := hsupp_lim hlim j hx
        obtain ⟨y, hyβ, hdy⟩ := (ih β hβ (hβ.le.trans hα)).img_exact j x hx_rng hxβ
        exact ⟨y, Finsupp.supported_mono (hS_mono hβ.le (j + 1)) hyβ, hdy⟩
  let F (α : Ordinal.{u}) : Submodule T M := (Finsupp.supported T T (S α 0)).map ε
  have hF_mono : Monotone F := fun α β hab ↦
    Submodule.map_mono (Finsupp.supported_mono (hS_mono hab 0))
  have hF0 : F 0 = ⊥ := by dsimp only [F]; rw [hS0 0, Finsupp.supported_empty, Submodule.map_bot]
  have hFlim : ∀ ⦃α : Ordinal.{u}⦄, α ≤ κ → Order.IsSuccLimit α → F α = ⨆ β < α, F β := by
    intro α _ hlim; refine le_antisymm ?_ (iSup₂_le fun β hβ ↦ hF_mono hβ.le)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨β, hβ, hxβ⟩ := hsupp_lim hlim 0 hx
    exact (le_iSup₂_of_le β hβ le_rfl : F β ≤ ⨆ γ < α, F γ) ⟨x, hxβ, rfl⟩
  have hStop : S κ 0 = Set.univ := Set.eq_univ_iff_forall.mpr fun i ↦ by
    obtain ⟨x, rfl⟩ := henumI i
    have hβ : (Ordinal.ToType.toOrd x).val < κ := (Ordinal.ToType.toOrd x).property
    have hβ1 : (Ordinal.ToType.toOrd x).val + 1 ≤ κ :=
      Order.succ_eq_add_one (Ordinal.ToType.toOrd x).val ▸ Order.succ_le_of_lt hβ
    refine hS_mono hβ1 0 ?_
    rw [show enumI x = enumI (Ordinal.ToType.mk (Ordinal.ToType.toOrd x)) by
        rw [OrderIso.apply_symm_apply],
      hS_succ hβ (hS_exact _ hβ.le)]
    exact (stepBasis _ hβ _ (hS_exact _ hβ.le)).property.2.2.1
  have hFtop : F κ = ⊤ := by
    dsimp only [F]; rw [hStop, Finsupp.supported_univ, Submodule.map_top,
      LinearMap.range_eq_top.mpr hε]
  refine ModuleCat.hasProjectiveDimensionLE_of_smooth_filtration F hF_mono hF0 hFlim hFtop d
    fun α hα ↦ ?_
  have hSα := hS_exact α hα.le
  have _ : ∀ j : ℕ, Countable ↥(S (α + 1) j \ S α j) := fun j ↦ by
    rw [hS_succ hα hSα]; exact ((stepBasis α hα (S α) hSα).property.2.1 j).to_subtype
  obtain ⟨dRel, εRel, hεRel, hEx0Rel, hExRel⟩ :=
    exists_rel_free_resolution_of_subcomplex_pair dMap ε hEx0 hEx (S α) (S (α + 1))
      (fun j ↦ hS_mono (Order.succ_eq_add_one α ▸ Order.le_succ α) j)
      hSα (hS_exact (α + 1) (Order.succ_eq_add_one α ▸ Order.succ_le_of_lt hα))
      (F α) (F (α + 1)) rfl rfl
  exact hcount (F (α + 1) ⧸ (F α).comap (F (α + 1)).subtype)
    (fun j ↦ ↥(S (α + 1) j \ S α j)) dRel εRel
    (fun k ↦ ⟨fun x ↦ (hEmpty k).false x.val⟩) hεRel hEx0Rel hExRel

end CountableFreeResolutionDevissage
