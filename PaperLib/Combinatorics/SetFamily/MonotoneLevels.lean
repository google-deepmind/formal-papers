module

public import PaperLib.Combinatorics.SetFamily.ForbiddenSubposet

import PaperLib.Order.Extension.LinearExtension

/-!
# Eventually Monotone Integer Functions, Level Antichains, and Bukh's Poset Conjecture

This module develops Boris Bukh's infinite middle-levels limit poset $\mathrm{Mon}(\mathbb{Z})$,
its integer rank and level antichain decomposition, the monotone level extremal invariant $l(P)$,
and Bukh's Middle-Levels Poset Conjecture:

1. **Eventually monotone integer functions (`Order.EventuallyMonotoneZ`)**: pointwise distributive
   lattice, order-reversing duality `Order.EventuallyMonotoneZ.dualIso`, step chains
   `Order.EventuallyMonotoneZ.step`, and symmetric-difference realization
   `Order.symmDiffOrderIsoEventuallyMonotoneZ`.
2. **Relative sums, integer rank, perturbations, and levels**: `Order.EventuallyMonotoneZ.relSum`,
   `Order.EventuallyMonotoneZ.rank`, `Order.EventuallyMonotoneZ.zeroBlock`, `Order.IsMonotoneLevel`,
   and rank fibers `Order.monotoneLevelOfRank`.
3. **Monotone level extremal number `Order.monotoneLevelEx`**: sharp bound $l(P) < |P|$ via linear
   extensions and threshold chains, invariance/monotonicity, and chain/antichain evaluations.
4. **Bukh's Middle-Levels Poset Conjecture (`Finset.SatisfiesBukhConjecture`,
   `Finset.BukhPosetConjecture`)**: $(1 + O(1 / n))$ equivalence, asymptotic density
   $\pi(P) = l(P)$, and unconditional verification for finite chains and finite antichains.

## Main declarations

- `Order.IsEventuallyMonotoneZ`, `Order.EventuallyMonotoneZ`, `Order.EventuallyMonotoneZ.dualIso`,
  `Order.symmDiffOrderIsoEventuallyMonotoneZ`.
- `Order.EventuallyMonotoneZ.baseStep`, `Order.EventuallyMonotoneZ.step`,
  `Order.EventuallyMonotoneZ.relSum`, `Order.EventuallyMonotoneZ.rank`,
  `Order.EventuallyMonotoneZ.zeroBlock`.
- `Order.IsMonotoneLevel`, `Order.monotoneLevelOfRank`, `Order.isMonotoneLevel_iff_exists_rank`.
- `Order.monotoneLevelEx`, `Order.monotoneLevelEx_lt_card`, `Order.monotoneLevelEx_fin_succ`,
  `Order.monotoneLevelEx_eq_zero_of_isAntichain`.
- `Finset.SatisfiesBukhConjecture`, `Finset.satisfiesBukhConjecture_iff_exists_mul_one_add`,
  `Finset.SatisfiesBukhConjecture.hasPosetAsymptoticDensity`, `Finset.BukhPosetConjecture`,
  `Finset.satisfiesBukhConjecture_fin_succ`, `Finset.satisfiesBukhConjecture_of_isAntichain`.

## References

* Boris Bukh, *Set families with a forbidden subposet*, arXiv:0803.3840 (2008) (source licensed
  under CC BY 3.0).
-/

open Finset Filter
open scoped Asymptotics Topology

@[expose] public section

namespace Order

section EventuallyMonotoneZ

/-- A map $f : \mathbb{Z} \to \mathrm{Fin}\,2$ is eventually monotone if $f(n) = 1$ near $+\infty$
and $f(n) = 0$ near $-\infty$. -/
def IsEventuallyMonotoneZ (f : ℤ → Fin 2) : Prop :=
  (∀ᶠ n in Filter.atTop, f n = 1) ∧ (∀ᶠ n in Filter.atBot, f n = 0)

/-- Definitional unfolding of `Order.IsEventuallyMonotoneZ`. -/
theorem isEventuallyMonotoneZ_def (f : ℤ → Fin 2) :
    IsEventuallyMonotoneZ f =
      ((∀ᶠ n in Filter.atTop, f n = 1) ∧ (∀ᶠ n in Filter.atBot, f n = 0)) := rfl

lemma isEventuallyMonotoneZ_iff {f : ℤ → Fin 2} :
    IsEventuallyMonotoneZ f ↔
      (∀ᶠ n in Filter.atTop, f n = 1) ∧ (∀ᶠ n in Filter.atBot, f n = 0) := Iff.rfl

/-- Uniform integer threshold criterion for `Order.IsEventuallyMonotoneZ`. -/
theorem isEventuallyMonotoneZ_iff_exists_int {f : ℤ → Fin 2} :
    IsEventuallyMonotoneZ f ↔ ∃ N : ℤ, ∀ n : ℤ, N ≤ n → f n = 1 ∧ f (-n) = 0 := by
  rw [isEventuallyMonotoneZ_iff, eventually_atTop, eventually_atBot]
  refine ⟨fun ⟨⟨N₁, hN₁⟩, ⟨N₂, hN₂⟩⟩ ↦ ⟨max N₁ (-N₂), fun n hn ↦
    ⟨hN₁ n (le_of_max_le_left hn), hN₂ (-n) (by have := le_of_max_le_right hn; omega)⟩⟩,
    fun ⟨N, hN⟩ ↦ ⟨⟨N, fun n hn ↦ (hN n hn).1⟩, ⟨-N, fun n hn ↦ ?_⟩⟩⟩
  simpa using (hN (-n) (by omega)).2

/-- Finite-disagreement criterion relative to $\mathbf{1}_{[0, \infty)}$. -/
theorem isEventuallyMonotoneZ_iff_finite_ne {f : ℤ → Fin 2} :
    IsEventuallyMonotoneZ f ↔ {n : ℤ | f n ≠ if 0 ≤ n then 1 else 0}.Finite := by
  rw [isEventuallyMonotoneZ_iff_exists_int]
  refine ⟨fun ⟨N, hN⟩ ↦ ?_, fun hfin ↦ ?_⟩
  · let M : ℤ := max N 1
    refine (Set.finite_Ioo (-M) M).subset fun n hn ↦ ?_
    rw [Set.mem_ofPred_eq] at hn; rw [Set.mem_Ioo]; by_contra hnot
    rcases le_or_gt M n with hge | hlt
    · have h1 : f n = 1 := (hN n ((le_max_left N 1).trans hge)).1
      have h0 : (0 : ℤ) ≤ n := by have := le_max_right N 1; omega
      exact hn (by simp [h1, h0])
    · have h1 : f n = 0 := by simpa using (hN (-n) (by have := le_max_left N 1; omega)).2
      have h0 : ¬ ((0 : ℤ) ≤ n) := by have := le_max_right N 1; omega
      exact hn (by simp [h1, h0])
  · obtain ⟨B₁, hB₁⟩ := hfin.bddAbove; obtain ⟨B₂, hB₂⟩ := hfin.bddBelow
    refine ⟨max (max (B₁ + 1) (1 - B₂)) 1, fun n hn ↦ ?_⟩
    have hn_not : ¬ (f n ≠ if 0 ≤ n then 1 else 0) := fun hm ↦ by have := hB₁ hm; omega
    have hmn_not : ¬ (f (-n) ≠ if 0 ≤ -n then 1 else 0) := fun hm ↦ by have := hB₂ hm; omega
    rw [not_not, ite_eq_left (by omega)] at hn_not
    rw [not_not, ite_eq_right (by omega)] at hmn_not
    exact ⟨hn_not, hmn_not⟩

/-- The type $\mathrm{Mon}(\mathbb{Z})$ of eventually monotone maps $\mathbb{Z} \to
\mathrm{Fin}\,2$. -/
def EventuallyMonotoneZ : Type := {f : ℤ → Fin 2 // IsEventuallyMonotoneZ f}

namespace EventuallyMonotoneZ

/-- Constructor for `Order.EventuallyMonotoneZ`. -/
def mk (f : ℤ → Fin 2) (hf : IsEventuallyMonotoneZ f) : EventuallyMonotoneZ := ⟨f, hf⟩

/-- Function coercion from `Order.EventuallyMonotoneZ` to `ℤ → Fin 2`. -/
instance instDFunLike : DFunLike EventuallyMonotoneZ ℤ (fun _ ↦ Fin 2) where
  coe f := f.val
  coe_injective _ _ h := Subtype.ext h

@[simp, grind =] lemma coe_mk (f : ℤ → Fin 2) (hf : IsEventuallyMonotoneZ f) :
    (mk f hf : ℤ → Fin 2) = f := rfl

@[simp, grind =] lemma mk_apply (f : ℤ → Fin 2) (hf : IsEventuallyMonotoneZ f) (n : ℤ) :
    mk f hf n = f n := rfl

/-- Pointwise extensionality for `Order.EventuallyMonotoneZ`. -/
@[ext] theorem ext {f g : EventuallyMonotoneZ} (h : ∀ n : ℤ, f n = g n) : f = g :=
  DFunLike.ext f g h

/-- Every `f : EventuallyMonotoneZ` satisfies `Order.IsEventuallyMonotoneZ`. -/
theorem isEventuallyMonotoneZ (f : EventuallyMonotoneZ) : IsEventuallyMonotoneZ f := f.property

/-- Every `f : EventuallyMonotoneZ` eventually equals $1$ at $+\infty$. -/
theorem eventually_atTop_eq_one (f : EventuallyMonotoneZ) : ∀ᶠ n in Filter.atTop, f n = 1 :=
    f.property.1

/-- Every `f : EventuallyMonotoneZ` eventually equals $0$ at $-\infty$. -/
theorem eventually_atBot_eq_zero (f : EventuallyMonotoneZ) : ∀ᶠ n in Filter.atBot, f n = 0 :=
    f.property.2

/-- Uniform threshold witness for `f : EventuallyMonotoneZ`. -/
theorem exists_int (f : EventuallyMonotoneZ) :
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n → f n = 1 ∧ f (-n) = 0 :=
        isEventuallyMonotoneZ_iff_exists_int.mp f.property

/-- Common upper threshold above which all members of a finite subset equal $1$. -/
theorem exists_forall_ge_eq_one (S : Finset EventuallyMonotoneZ) :
    ∃ n₀ : ℤ, ∀ f ∈ S, ∀ n : ℤ, n₀ ≤ n → f n = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ hf ↦ False.elim (notMem_empty _ hf)⟩
  | insert g S _ ih =>
    obtain ⟨n₁, hn₁⟩ := ih; obtain ⟨n₂, hn₂⟩ := g.exists_int
    refine ⟨max n₁ n₂, fun f hf n hn ↦ ?_⟩
    rcases mem_insert.mp hf with rfl | hfS
    · exact (hn₂ n ((le_max_right n₁ n₂).trans hn)).1
    · exact hn₁ f hfS n ((le_max_left n₁ n₂).trans hn)

/-- Pointwise partial order on `Order.EventuallyMonotoneZ`. -/
instance instPartialOrder : PartialOrder EventuallyMonotoneZ :=
  PartialOrder.lift DFunLike.coe DFunLike.coe_injective

lemma le_iff {f g : EventuallyMonotoneZ} : f ≤ g ↔ ∀ n : ℤ, f n ≤ g n := Iff.rfl

lemma lt_iff {f g : EventuallyMonotoneZ} : f < g ↔ (∀ n : ℤ, f n ≤ g n) ∧ ∃ n : ℤ, f n < g n := by
  rw [lt_iff_le_and_ne, le_iff]
  refine and_congr_right fun hle ↦ ⟨fun hne ↦ ?_, fun ⟨n, hn⟩ h_eq ↦ hn.ne (by rw [h_eq])⟩
  by_contra! hall; exact hne (ext fun n ↦ le_antisymm (hle n) (hall n))

/-- Pointwise supremum on `Order.EventuallyMonotoneZ`. -/
instance instMax : Max EventuallyMonotoneZ where
  max f g := mk (fun n ↦ f n ⊔ g n) <| isEventuallyMonotoneZ_iff.mpr
    ⟨(f.eventually_atTop_eq_one.and g.eventually_atTop_eq_one).mono fun _ ⟨hf, hg⟩ ↦ by
      simp [hf, hg],
     (f.eventually_atBot_eq_zero.and g.eventually_atBot_eq_zero).mono fun _ ⟨hf, hg⟩ ↦ by
      simp [hf, hg]⟩

/-- Pointwise infimum on `Order.EventuallyMonotoneZ`. -/
instance instMin : Min EventuallyMonotoneZ where
  min f g := mk (fun n ↦ f n ⊓ g n) <| isEventuallyMonotoneZ_iff.mpr
    ⟨(f.eventually_atTop_eq_one.and g.eventually_atTop_eq_one).mono fun _ ⟨hf, hg⟩ ↦ by
      simp [hf, hg],
     (f.eventually_atBot_eq_zero.and g.eventually_atBot_eq_zero).mono fun _ ⟨hf, hg⟩ ↦ by
      simp [hf, hg]⟩

/-- Pointwise distributive lattice structure on `Order.EventuallyMonotoneZ`. -/
instance instDistribLattice : DistribLattice EventuallyMonotoneZ where
  sup := (· ⊔ ·)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ n := sup_le (h₁ n) (h₂ n)
  inf := (· ⊓ ·)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ n := le_inf (h₁ n) (h₂ n)
  le_sup_inf _ _ _ _ := le_sup_inf

@[simp, grind =] lemma sup_apply (f g : EventuallyMonotoneZ) (n : ℤ) : (f ⊔ g) n = f n ⊔ g n := rfl

@[simp, grind =] lemma inf_apply (f g : EventuallyMonotoneZ) (n : ℤ) : (f ⊓ g) n = f n ⊓ g n := rfl

/-- The base step function $g_0 = \mathbf{1}_{[0, \infty)} \in \mathrm{Mon}(\mathbb{Z})$. -/
def baseStep : EventuallyMonotoneZ :=
  mk (fun n ↦ if 0 ≤ n then 1 else 0) <| isEventuallyMonotoneZ_iff_exists_int.mpr
    ⟨1, fun _ hn ↦ ⟨ite_eq_left (by omega), ite_eq_right (by omega)⟩⟩

/-- Definitional unfolding of `Order.EventuallyMonotoneZ.baseStep`. -/
theorem baseStep_def : (baseStep : ℤ → Fin 2) = fun n ↦ if 0 ≤ n then 1 else 0 := rfl

@[simp, grind =] lemma baseStep_apply (n : ℤ) : baseStep n = if 0 ≤ n then 1 else 0 := rfl

/-- Finite disagreement of any `f : EventuallyMonotoneZ` with `baseStep`. -/
theorem finite_ne_baseStep (f : EventuallyMonotoneZ) : {n : ℤ | f n ≠ baseStep n}.Finite :=
  isEventuallyMonotoneZ_iff_finite_ne.mp f.isEventuallyMonotoneZ

/-- The threshold step function $g_r = \mathbf{1}_{[-r, \infty)} \in \mathrm{Mon}(\mathbb{Z})$. -/
def step (r : ℤ) : EventuallyMonotoneZ :=
  mk (fun n ↦ if -r ≤ n then 1 else 0) <| isEventuallyMonotoneZ_iff_exists_int.mpr
    ⟨max (-r) (r + 1), fun n hn ↦ ⟨ite_eq_left ((le_max_left _ _).trans hn),
      ite_eq_right (by have := (le_max_right (-r) (r + 1)).trans hn; omega)⟩⟩

/-- Definitional unfolding of `Order.EventuallyMonotoneZ.step`. -/
theorem step_def (r : ℤ) : (step r : ℤ → Fin 2) = fun n ↦ if -r ≤ n then 1 else 0 := rfl

@[simp, grind =] lemma step_apply (r n : ℤ) : step r n = if -r ≤ n then 1 else 0 := rfl

@[simp] lemma step_zero : step 0 = baseStep := by ext n; simp

/-- Strict monotonicity of $r \mapsto g_r = \mathbf{1}_{[-r, \infty)}$. -/
theorem step_strictMono : StrictMono step := fun r₁ r₂ hr ↦ lt_iff.mpr
  ⟨fun n ↦ by simp only [step_apply]; split_ifs <;> omega,
   -r₂, by simp only [step_apply, le_refl, ↓reduceIte]; rw [ite_eq_right (by omega)]; decide⟩

/-- Monotonicity of `Order.EventuallyMonotoneZ.step`. -/
theorem step_mono : Monotone step := step_strictMono.monotone

@[simp, grind =] lemma step_le_step_iff {r₁ r₂ : ℤ} : step r₁ ≤ step r₂ ↔ r₁ ≤ r₂ :=
  step_strictMono.le_iff_le

@[simp, grind =] lemma step_lt_step_iff {r₁ r₂ : ℤ} : step r₁ < step r₂ ↔ r₁ < r₂ :=
  step_strictMono.lt_iff_lt

theorem step_injective : Function.Injective step := step_strictMono.injective

private lemma fin_two_one_sub_le_iff (x y : Fin 2) : 1 - x ≤ 1 - y ↔ y ≤ x := by
  fin_cases x <;> fin_cases y <;> decide

private lemma fin_two_cast_one_sub (x : Fin 2) : ((1 - x : Fin 2) : ℤ) = 1 - (x : ℤ) := by
  fin_cases x <;> decide

/-- Order-reversing self-duality $\mathrm{Mon}(\mathbb{Z})^{\mathrm{op}} \simeq_o
\mathrm{Mon}(\mathbb{Z})$ sending $f$ to $n \mapsto 1 - f(-n)$. -/
def dualIso : EventuallyMonotoneZᵒᵈ ≃o EventuallyMonotoneZ where
  toFun f := mk (fun n ↦ 1 - (OrderDual.ofDual f) (-n)) <| by
    obtain ⟨N, hN⟩ := (OrderDual.ofDual f).exists_int
    exact isEventuallyMonotoneZ_iff_exists_int.mpr ⟨N, fun n hn ↦ by
      obtain ⟨h1, h0⟩ := hN n hn; simp [h1, h0]⟩
  invFun g := OrderDual.toDual <| mk (fun n ↦ 1 - g (-n)) <| by
    obtain ⟨N, hN⟩ := g.exists_int
    exact isEventuallyMonotoneZ_iff_exists_int.mpr ⟨N, fun n hn ↦ by
      obtain ⟨h1, h0⟩ := hN n hn; simp [h1, h0]⟩
  left_inv f := OrderDual.ofDual.injective (ext fun _ ↦ by simp)
  right_inv g := ext fun _ ↦ by simp
  map_rel_iff' {f₁ f₂} := by
    dsimp only [Equiv.coe_fn_mk]; rw [le_iff]
    change (∀ n : ℤ, 1 - (OrderDual.ofDual f₁) (-n) ≤ 1 - (OrderDual.ofDual f₂) (-n)) ↔
      OrderDual.ofDual f₂ ≤ OrderDual.ofDual f₁
    rw [le_iff]
    exact ⟨fun h n ↦ (fin_two_one_sub_le_iff _ _).mp (by simpa using h (-n)),
      fun h n ↦ (fin_two_one_sub_le_iff _ _).mpr (h (-n))⟩

@[simp, grind =] lemma dualIso_apply (f : EventuallyMonotoneZᵒᵈ) (n : ℤ) :
    dualIso f n = 1 - (OrderDual.ofDual f) (-n) := rfl

@[simp, grind =] lemma ofDual_dualIso_symm_apply (g : EventuallyMonotoneZ) (n : ℤ) :
    (OrderDual.ofDual (dualIso.symm g)) n = 1 - g (-n) := rfl

/-- Applying $f \mapsto f^*$ twice returns $f$. -/
@[simp] theorem dualIso_toDual_involutive (f : EventuallyMonotoneZ) :
    dualIso (OrderDual.toDual (dualIso (OrderDual.toDual f))) = f := ext fun _ ↦ by simp

@[simp] theorem dualIso_toDual_baseStep : dualIso (OrderDual.toDual baseStep) = step (-1) := by
  ext n; simp only [dualIso_apply, OrderDual.ofDual_toDual, baseStep_apply, step_apply, neg_neg]
  split_ifs <;> first | decide | omega

@[simp] theorem dualIso_toDual_step (r : ℤ) :
    dualIso (OrderDual.toDual (step r)) = step (-r - 1) := by
  ext n; simp only [dualIso_apply, OrderDual.ofDual_toDual, step_apply]
  split_ifs <;> first | decide | omega

end EventuallyMonotoneZ

end EventuallyMonotoneZ

end Order

end

public section

namespace Order

/-- Symmetric-difference realization of $\mathrm{Mon}(\mathbb{Z})$: for any $Y \subseteq
\mathbb{Z}$ with both $Y$ and $Y^{\mathrm{c}}$ infinite, $\{X \subseteq \mathbb{Z} : |X \triangle Y|
< \infty\}$ ordered by inclusion is order-isomorphic to `Order.EventuallyMonotoneZ`. -/
noncomputable def symmDiffOrderIsoEventuallyMonotoneZ {Y : Set ℤ}
    (hY : Y.Infinite) (hYc : Yᶜ.Infinite) :
    {X : Set ℤ // (symmDiff X Y).Finite} ≃o EventuallyMonotoneZ :=
  let _ : Infinite Y := hY.to_subtype
  let _ : Infinite (Yᶜ : Set ℤ) := hYc.to_subtype
  let eY : ℕ ≃ Y := Classical.choice <| Function.Embedding.antisymm (Infinite.natEmbedding Y)
    ((Function.Embedding.subtype _).trans Equiv.intEquivNat.toEmbedding)
  let eYc : ℕ ≃ (Yᶜ : Set ℤ) := Classical.choice <| Function.Embedding.antisymm
    (Infinite.natEmbedding (Yᶜ : Set ℤ))
    ((Function.Embedding.subtype _).trans Equiv.intEquivNat.toEmbedding)
  let sc : Y ⊕ (Yᶜ : Set ℤ) ≃ ℤ := @Equiv.Set.sumCompl ℤ Y (Classical.decPred _)
  let τ : ℤ ≃ ℤ := Equiv.intEquivNatSumNat.trans ((Equiv.sumCongr eY eYc).trans sc)
  have hτ : ∀ n : ℤ, τ n ∈ Y ↔ 0 ≤ n := fun n ↦ by
    cases n with
    | ofNat k =>
      exact (rfl : τ (Int.ofNat k) =
          (eY k).val) ▸ iff_of_true (eY k).property (Int.natCast_nonneg k)
    | negSucc k =>
      exact (rfl : τ (Int.negSucc k) = (eYc k).val) ▸ iff_of_false (eYc k).property (by omega)
  { toFun := fun X ↦ EventuallyMonotoneZ.mk
      (fun n ↦ @ite _ (τ n ∈ X.val) (Classical.propDecidable _) 1 0) <| by
        rw [isEventuallyMonotoneZ_iff_finite_ne]
        refine (X.property.preimage τ.injective.injOn).subset fun n hn ↦ ?_
        rw [Set.mem_ofPred_eq] at hn; rw [Set.mem_preimage, Set.mem_symmDiff]
        by_cases hX : τ n ∈ X.val <;> by_cases h0 : 0 ≤ n
        · exact False.elim (hn (by simp [hX, h0]))
        · exact Or.inl ⟨hX, (hτ n).not.mpr h0⟩
        · exact Or.inr ⟨(hτ n).mpr h0, hX⟩
        · exact False.elim (hn (by simp [hX, h0]))
    invFun := fun f ↦ ⟨{m : ℤ | f (τ.symm m) = 1}, by
      refine (f.finite_ne_baseStep.image τ).subset fun m hm ↦ ⟨τ.symm m, ?_, τ.apply_symm_apply m⟩
      rw [Set.mem_symmDiff] at hm; rw [Set.mem_ofPred_eq, EventuallyMonotoneZ.baseStep_apply]
      have hτm : m ∈ Y ↔ 0 ≤ τ.symm m := by simpa using hτ (τ.symm m)
      rcases hm with ⟨hf1, hmY⟩ | ⟨hmY, hf1⟩
      · rw [Set.mem_ofPred_eq] at hf1; rw [hf1, ite_eq_right (hτm.not.mp hmY)]; decide
      · rw [Set.mem_ofPred_eq] at hf1; rwa [ite_eq_left (hτm.mp hmY)]⟩
    left_inv := fun X ↦ by
      ext m; rw [Set.mem_ofPred_eq, EventuallyMonotoneZ.mk_apply, τ.apply_symm_apply]
      by_cases hm : m ∈ X.val <;> simp [hm]
    right_inv := fun f ↦ EventuallyMonotoneZ.ext fun n ↦ by
      rw [EventuallyMonotoneZ.mk_apply]
      have hmem : (τ n ∈ {m : ℤ | f (τ.symm m) = 1}) ↔ f n = 1 := by
        rw [Set.mem_ofPred_eq, τ.symm_apply_apply]
      by_cases hf1 : f n = 1
      · rw [ite_eq_left (hmem.mpr hf1), hf1]
      · rw [ite_eq_right (hmem.not.mpr hf1)]; generalize f n = a at hf1 ⊢; fin_cases a <;> simp_all
    map_rel_iff' := fun {X₁ X₂} ↦ by
      dsimp only [Equiv.coe_fn_mk]; rw [EventuallyMonotoneZ.le_iff]
      refine ⟨fun h m hm ↦ ?_, fun h n ↦ ?_⟩
      · have hn := h (τ.symm m)
        rw [EventuallyMonotoneZ.mk_apply, EventuallyMonotoneZ.mk_apply, τ.apply_symm_apply,
          ite_eq_left hm] at hn
        by_cases hm₂ : m ∈ X₂.val
        · exact hm₂
        · rw [ite_eq_right hm₂] at hn; exact absurd hn (by decide)
      · rw [EventuallyMonotoneZ.mk_apply, EventuallyMonotoneZ.mk_apply]
        by_cases hn₁ : τ n ∈ X₁.val
        · rw [ite_eq_left hn₁, ite_eq_left (h hn₁)]
        · rw [ite_eq_right hn₁]; exact Fin.zero_le _ }

end Order

end

@[expose] public section

namespace Order

section RelSumRankAndZeroBlock

namespace EventuallyMonotoneZ

/-- For any $f, g \in \mathrm{Mon}(\mathbb{Z})$, $n \mapsto f(n) - g(n)$ has finite support. -/
theorem hasFiniteSupport_sub (f g : EventuallyMonotoneZ) :
    Function.HasFiniteSupport (fun n : ℤ ↦ (f n : ℤ) - (g n : ℤ)) := by
  obtain ⟨N₁, hN₁⟩ := f.exists_int; obtain ⟨N₂, hN₂⟩ := g.exists_int
  let M : ℤ := max (max N₁ N₂) 1
  refine (Set.finite_Ioo (-M) M).subset fun n hn ↦ ?_
  rw [Function.mem_support, sub_ne_zero] at hn; rw [Set.mem_Ioo]; by_contra hnot
  rcases le_or_gt M n with hge | hlt
  · have hf : f n = 1 := (hN₁ n ((le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hge))).1
    have hg : g n = 1 := (hN₂ n ((le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hge))).1
    exact hn (by rw [hf, hg])
  · have hneg : max N₁ N₂ ≤ -n := by have := le_max_left (max N₁ N₂) 1; omega
    have hf : f n = 0 := by simpa using (hN₁ (-n) ((le_max_left N₁ N₂).trans hneg)).2
    have hg : g n = 0 := by simpa using (hN₂ (-n) ((le_max_right N₁ N₂).trans hneg)).2
    exact hn (by rw [hf, hg])

/-- Finitely supported relative sum $\Delta(f, g) := \sum_{n \in \mathbb{Z}} (f(n) - g(n))$. -/
noncomputable def relSum (f g : EventuallyMonotoneZ) : ℤ := ∑' n : ℤ, ((f n : ℤ) - (g n : ℤ))

/-- Definitional unfolding of `Order.EventuallyMonotoneZ.relSum`. -/
theorem relSum_def (f g : EventuallyMonotoneZ) :
    f.relSum g = ∑' n : ℤ, ((f n : ℤ) - (g n : ℤ)) := rfl

/-- Evaluation of `relSum` on any finite superset outside which $f$ and $g$ agree. -/
theorem relSum_eq_sum {f g : EventuallyMonotoneZ} {s : Finset ℤ}
    (hs : ∀ n : ℤ, n ∉ s → f n = g n) : f.relSum g = ∑ n ∈ s, ((f n : ℤ) - (g n : ℤ)) :=
  tsum_eq_sum fun n hn ↦ by rw [hs n hn, sub_self]

private lemma exists_finset_eq_outside (f g : EventuallyMonotoneZ) :
    ∃ s : Finset ℤ, ∀ n : ℤ, n ∉ s → f n = g n := by
  classical
  refine ⟨(hasFiniteSupport_sub f g).toFinset, fun n hn ↦ ?_⟩
  have h0 : ((f n : ℤ) - (g n : ℤ)) = 0 := by
    by_contra hne; exact hn ((Set.Finite.mem_toFinset _).mpr hne)
  exact Fin.val_injective (Int.ofNat.inj (sub_eq_zero.mp h0))

@[simp] theorem relSum_self (f : EventuallyMonotoneZ) : f.relSum f = 0 := by simp [relSum_def]

/-- Antisymmetry of the relative sum: $\Delta(f, g) = -\Delta(g, f)$. -/
theorem relSum_swap (f g : EventuallyMonotoneZ) : f.relSum g = -g.relSum f := by
  obtain ⟨s, hs⟩ := exists_finset_eq_outside f g
  rw [relSum_eq_sum hs, relSum_eq_sum fun n hn ↦ (hs n hn).symm, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (neg_sub _ _).symm

/-- Additive cocycle identity: $\Delta(f, h) = \Delta(f, g) + \Delta(g, h)$. -/
theorem relSum_trans (f g h : EventuallyMonotoneZ) : f.relSum h = f.relSum g + g.relSum h := by
  classical
  obtain ⟨s₁, hs₁⟩ := exists_finset_eq_outside f g
  obtain ⟨s₂, hs₂⟩ := exists_finset_eq_outside g h
  let s := s₁ ∪ s₂
  rw [relSum_eq_sum (s := s) (fun n hn ↦ hs₁ n fun hm ↦ hn (mem_union_left s₂ hm)),
    relSum_eq_sum (s := s) (fun n hn ↦ hs₂ n fun hm ↦ hn (mem_union_right s₁ hm)),
    relSum_eq_sum (s := s) (fun n hn ↦ (hs₁ n fun hm ↦ hn (mem_union_left s₂ hm)).trans
      (hs₂ n fun hm ↦ hn (mem_union_right s₁ hm))), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (sub_add_sub_cancel _ _ _).symm

/-- Pointwise inequality $f \le g$ implies $\Delta(g, f) \ge 0$. -/
theorem relSum_nonneg_of_le {f g : EventuallyMonotoneZ} (hfg : f ≤ g) : 0 ≤ g.relSum f := by
  obtain ⟨s, hs⟩ := exists_finset_eq_outside g f
  rw [relSum_eq_sum hs]; exact Finset.sum_nonneg fun n _ ↦ sub_nonneg.mpr (Int.ofNat_le.mpr (hfg n))

/-- Strict inequality $f < g$ implies strict positivity $\Delta(g, f) > 0$. -/
theorem relSum_pos_of_lt {f g : EventuallyMonotoneZ} (hfg : f < g) : 0 < g.relSum f := by
  classical
  obtain ⟨hle, n₀, hn₀⟩ := lt_iff.mp hfg; obtain ⟨s, hs⟩ := exists_finset_eq_outside g f
  rw [relSum_eq_sum (s := insert n₀ s) fun n hn ↦ hs n fun hns ↦ hn (mem_insert_of_mem hns)]
  exact Finset.sum_pos' (fun n _ ↦ sub_nonneg.mpr (Int.ofNat_le.mpr (hle n)))
    ⟨n₀, mem_insert_self n₀ s, sub_pos.mpr (Int.ofNat_lt.mpr hn₀)⟩

/-- Order-reversal duality negates relative sums: $\Delta(f^*, g^*) = -\Delta(f, g)$. -/
theorem relSum_dualIso (f g : EventuallyMonotoneZ) :
    (dualIso (OrderDual.toDual f)).relSum (dualIso (OrderDual.toDual g)) = -f.relSum g := by
  obtain ⟨s, hs⟩ := exists_finset_eq_outside f g
  let t : Finset ℤ := s.map ⟨Neg.neg, neg_injective⟩
  have ht : ∀ n : ℤ, n ∉ t →
      dualIso (OrderDual.toDual f) n = dualIso (OrderDual.toDual g) n := fun n hn ↦ by
    simp [hs (-n) fun hms ↦ hn (mem_map.mpr ⟨-n, hms, neg_neg n⟩)]
  rw [relSum_eq_sum ht, relSum_eq_sum hs, Finset.sum_map, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, dualIso_apply, OrderDual.ofDual_toDual, neg_neg,
    fin_two_cast_one_sub]; ring

/-- The integer rank $\mathrm{rank}(f) := \Delta(f, g_0)$ of $f \in \mathrm{Mon}(\mathbb{Z})$. -/
noncomputable def rank (f : EventuallyMonotoneZ) : ℤ := f.relSum baseStep

/-- Definitional unfolding of `Order.EventuallyMonotoneZ.rank`. -/
theorem rank_def (f : EventuallyMonotoneZ) : f.rank = f.relSum baseStep := rfl

/-- Rank difference formula: $\Delta(f, g) = \mathrm{rank}(f) - \mathrm{rank}(g)$. -/
theorem relSum_eq_rank_sub_rank (f g : EventuallyMonotoneZ) : f.relSum g = f.rank - g.rank := by
  rw [rank_def, rank_def, relSum_trans f baseStep g, relSum_swap baseStep g, sub_eq_add_neg]

/-- Modular lattice valuation identity for `Order.EventuallyMonotoneZ.rank`. -/
theorem rank_sup_add_rank_inf (f g : EventuallyMonotoneZ) :
    (f ⊔ g).rank + (f ⊓ g).rank = f.rank + g.rank := by
  suffices h : (f ⊔ g).relSum f + (f ⊓ g).relSum g = 0 by
    rw [relSum_eq_rank_sub_rank, relSum_eq_rank_sub_rank] at h; omega
  classical
  obtain ⟨s₁, hs₁⟩ := exists_finset_eq_outside (f ⊔ g) f
  obtain ⟨s₂, hs₂⟩ := exists_finset_eq_outside (f ⊓ g) g
  let s := s₁ ∪ s₂
  rw [relSum_eq_sum (s := s) (fun n hn ↦ hs₁ n fun hm ↦ hn (mem_union_left s₂ hm)),
    relSum_eq_sum (s := s) (fun n hn ↦ hs₂ n fun hm ↦ hn (mem_union_right s₁ hm)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [sup_apply, inf_apply]; generalize f n = a, g n = b; fin_cases a <;> fin_cases b <;> decide

@[simp] theorem rank_baseStep : baseStep.rank = 0 := relSum_self baseStep

@[simp] theorem rank_step (r : ℤ) : (step r).rank = r := by
  rw [rank_def]; rcases le_or_gt 0 r with hr | hr
  · rw [relSum_eq_sum (s := Finset.Ico (-r) 0)]
    · have hconst : ∀ n ∈ Finset.Ico (-r) (0 : ℤ), ((step r n : ℤ) - (baseStep n : ℤ)) = 1 :=
        fun n hn ↦ by
          rw [Finset.mem_Ico] at hn
          rw [step_apply, baseStep_apply, ite_eq_left hn.1, ite_eq_right (not_le.mpr hn.2)]; rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Int.card_Ico, sub_neg_eq_add, zero_add,
        nsmul_one, Int.toNat_of_nonneg hr]
    · intro n hn; rw [Finset.mem_Ico] at hn; rw [step_apply, baseStep_apply]; split_ifs <;> omega
  · rw [relSum_eq_sum (s := Finset.Ico 0 (-r))]
    · have hconst : ∀ n ∈ Finset.Ico (0 : ℤ) (-r), ((step r n : ℤ) - (baseStep n : ℤ)) = -1 :=
        fun n hn ↦ by
          rw [Finset.mem_Ico] at hn
          rw [step_apply, baseStep_apply, ite_eq_right (not_le.mpr hn.2), ite_eq_left hn.1]; rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Int.card_Ico, sub_zero, nsmul_eq_mul,
        Int.toNat_of_nonneg (by omega : 0 ≤ -r)]; ring
    · intro n hn; rw [Finset.mem_Ico] at hn; rw [step_apply, baseStep_apply]; split_ifs <;> omega

/-- Strict monotonicity of `Order.EventuallyMonotoneZ.rank`. -/
theorem rank_strictMono : StrictMono rank := fun _ _ hfg ↦ by
  have hpos := relSum_pos_of_lt hfg; rw [relSum_eq_rank_sub_rank] at hpos; omega

/-- Monotonicity of `Order.EventuallyMonotoneZ.rank`. -/
theorem rank_mono : Monotone rank := rank_strictMono.monotone

/-- Affine negation of rank under duality: $\mathrm{rank}(f^*) = -\mathrm{rank}(f) - 1$. -/
theorem rank_dualIso (f : EventuallyMonotoneZ) :
    (dualIso (OrderDual.toDual f)).rank = -f.rank - 1 := by
  have h := relSum_dualIso f baseStep
  rw [dualIso_toDual_baseStep, relSum_eq_rank_sub_rank, rank_step, ← rank_def] at h; omega

/-- Finite block-zeroing perturbation setting values on $[n_0, n_0 + d)$ to $0$. -/
def zeroBlock (f : EventuallyMonotoneZ) (n₀ : ℤ) (d : ℕ) : EventuallyMonotoneZ :=
  mk (fun n ↦ if n₀ ≤ n ∧ n < n₀ + (d : ℤ) then 0 else f n) <| by
    obtain ⟨N, hN⟩ := f.exists_int
    refine isEventuallyMonotoneZ_iff_exists_int.mpr
      ⟨max N (max (n₀ + (d : ℤ)) (-n₀ + 1)), fun n hn ↦ ?_⟩
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hge : n₀ + (d : ℤ) ≤ n := (le_max_left _ _).trans ((le_max_right N _).trans hn)
    have hle : -n < n₀ := by
      have := (le_max_right (n₀ + (d : ℤ)) (-n₀ + 1)).trans ((le_max_right N _).trans hn); omega
    exact ⟨by rw [ite_eq_right (by omega)]; exact (hN n hnN).1,
      by rw [ite_eq_right (by omega)]; exact (hN n hnN).2⟩

/-- Definitional unfolding of `Order.EventuallyMonotoneZ.zeroBlock`. -/
theorem zeroBlock_def (f : EventuallyMonotoneZ) (n₀ : ℤ) (d : ℕ) :
    (f.zeroBlock n₀ d : ℤ → Fin 2) =
      fun n ↦ if n₀ ≤ n ∧ n < n₀ + (d : ℤ) then 0 else f n := rfl

@[simp, grind =] lemma zeroBlock_apply (f : EventuallyMonotoneZ) (n₀ : ℤ) (d : ℕ) (n : ℤ) :
    f.zeroBlock n₀ d n = if n₀ ≤ n ∧ n < n₀ + (d : ℤ) then 0 else f n := rfl

@[simp] theorem zeroBlock_zero (f : EventuallyMonotoneZ) (n₀ : ℤ) : f.zeroBlock n₀ 0 = f :=
  ext fun n ↦ by rw [zeroBlock_apply, ite_eq_right (by omega)]

/-- Zeroing $[n_0, n_0 + d)$ never increases $f$. -/
theorem zeroBlock_le (f : EventuallyMonotoneZ) (n₀ : ℤ) (d : ℕ) : f.zeroBlock n₀ d ≤ f := fun n ↦ by
  rw [zeroBlock_apply]
  split_ifs
  · exact Fin.zero_le _
  · exact le_rfl

/-- `zeroBlock` is antitone in the block length $d$. -/
theorem zeroBlock_anti (f : EventuallyMonotoneZ) (n₀ : ℤ) : Antitone (f.zeroBlock n₀) :=
  fun d₁ d₂ hd n ↦ by
    rw [zeroBlock_apply, zeroBlock_apply]
    by_cases h1 : n₀ ≤ n ∧ n < n₀ + (d₁ : ℤ)
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
    · split_ifs
      · exact Fin.zero_le _
      · exact le_rfl

/-- Whenever $d > 0$, `f.zeroBlock n₀ d` vanishes at $n_0$. -/
theorem zeroBlock_apply_self_of_pos (f : EventuallyMonotoneZ) (n₀ : ℤ) {d : ℕ} (hd : 0 < d) :
    f.zeroBlock n₀ d n₀ = 0 := by rw [zeroBlock_apply, ite_eq_left ⟨le_rfl, by omega⟩]

/-- If $f(n) = 1$ for all $n \ge n_0$, zeroing $[n_0, n_0 + d)$ shifts rank by $-d$. -/
theorem rank_zeroBlock {f : EventuallyMonotoneZ} {n₀ : ℤ} (d : ℕ)
    (hf : ∀ n : ℤ, n₀ ≤ n → f n = 1) : (f.zeroBlock n₀ d).rank = f.rank - (d : ℤ) := by
  have hrel : (f.zeroBlock n₀ d).relSum f = -(d : ℤ) := by
    rw [relSum_eq_sum (s := Finset.Ico n₀ (n₀ + (d : ℤ)))]
    · have hconst : ∀ n ∈ Finset.Ico n₀ (n₀ + (d : ℤ)),
          (((f.zeroBlock n₀ d n : Fin 2) : ℤ) - (f n : ℤ)) = -1 := fun n hn ↦ by
        rw [Finset.mem_Ico] at hn; rw [zeroBlock_apply, ite_eq_left ⟨hn.1, hn.2⟩, hf n hn.1]; rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Int.card_Ico, add_sub_cancel_left,
        Int.toNat_natCast]; simp
    · intro n hn; rw [Finset.mem_Ico] at hn; rw [zeroBlock_apply, ite_eq_right hn]
  rw [relSum_eq_rank_sub_rank] at hrel; omega

/-- If $f(n) = 1$ for all $n \ge n_0$, `f.zeroBlock n₀` is strictly antitone. -/
theorem zeroBlock_strictAnti {f : EventuallyMonotoneZ} {n₀ : ℤ}
    (hf : ∀ n : ℤ, n₀ ≤ n → f n = 1) : StrictAnti (f.zeroBlock n₀) := fun d₁ d₂ hd ↦
  lt_iff.mpr ⟨zeroBlock_anti f n₀ hd.le, n₀ + (d₁ : ℤ), by
    rw [zeroBlock_apply, zeroBlock_apply, ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega),
      hf _ (by omega)]; decide⟩

/-- Explicit strict-inequality form of `Order.EventuallyMonotoneZ.zeroBlock_strictAnti`. -/
theorem zeroBlock_lt_zeroBlock {f : EventuallyMonotoneZ} {n₀ : ℤ} {d₁ d₂ : ℕ}
    (hf : ∀ n : ℤ, n₀ ≤ n → f n = 1) (hd : d₁ < d₂) :
    f.zeroBlock n₀ d₂ < f.zeroBlock n₀ d₁ := zeroBlock_strictAnti hf hd

/-- If $f(n) = 1$ for all $n \ge n_0$ and $d > 0$, then `f.zeroBlock n₀ d < f`. -/
theorem zeroBlock_lt_self {f : EventuallyMonotoneZ} {n₀ : ℤ} {d : ℕ}
    (hf : ∀ n : ℤ, n₀ ≤ n → f n = 1) (hd : 0 < d) : f.zeroBlock n₀ d < f := by
  simpa using zeroBlock_strictAnti hf hd

end EventuallyMonotoneZ

end RelSumRankAndZeroBlock

section MonotoneLevels

/-- A subset $L \subseteq \mathrm{Mon}(\mathbb{Z})$ is a *level* if it is maximal among subsets
with pairwise zero relative sum. -/
def IsMonotoneLevel (L : Set EventuallyMonotoneZ) : Prop :=
  Maximal (fun S : Set EventuallyMonotoneZ ↦ ∀ f ∈ S, ∀ g ∈ S, f.relSum g = 0) L

/-- Definitional unfolding of `Order.IsMonotoneLevel`. -/
theorem isMonotoneLevel_def (L : Set EventuallyMonotoneZ) :
    IsMonotoneLevel L =
      Maximal (fun S : Set EventuallyMonotoneZ ↦ ∀ f ∈ S, ∀ g ∈ S, f.relSum g = 0) L := rfl

/-- The rank-$k$ fiber $\mathcal{L}_k := \{f \in \mathrm{Mon}(\mathbb{Z}) : \mathrm{rank}(f) =
k\}$. -/
def monotoneLevelOfRank (k : ℤ) : Set EventuallyMonotoneZ := {f | f.rank = k}

/-- Definitional unfolding of `Order.monotoneLevelOfRank`. -/
theorem monotoneLevelOfRank_def (k : ℤ) : monotoneLevelOfRank k = {f | f.rank = k} := rfl

@[simp, grind =] lemma mem_monotoneLevelOfRank {k : ℤ} {f : EventuallyMonotoneZ} :
    f ∈ monotoneLevelOfRank k ↔ f.rank = k := Iff.rfl

/-- Every rank fiber $\mathcal{L}_k$ is nonempty. -/
theorem monotoneLevelOfRank_nonempty (k : ℤ) : (monotoneLevelOfRank k).Nonempty :=
  ⟨EventuallyMonotoneZ.step k, by simp⟩

/-- Distinct integer ranks determine distinct fibers $\mathcal{L}_k$. -/
theorem monotoneLevelOfRank_injective : Function.Injective monotoneLevelOfRank := fun k₁ k₂ h ↦ by
  have hmem : EventuallyMonotoneZ.step k₁ ∈ monotoneLevelOfRank k₂ :=
    h ▸ (by simp : EventuallyMonotoneZ.step k₁ ∈ monotoneLevelOfRank k₁)
  simpa using hmem

/-- Every rank fiber $\mathcal{L}_k$ is infinite. -/
theorem monotoneLevelOfRank_infinite (k : ℤ) : (monotoneLevelOfRank k).Infinite := by
  let g := EventuallyMonotoneZ.step (k + 1)
  let φ : ℕ → EventuallyMonotoneZ := fun m ↦ g.zeroBlock (-(k + 1) + (m : ℤ)) 1
  have hmem : ∀ m : ℕ, φ m ∈ monotoneLevelOfRank k := fun m ↦ by
    rw [mem_monotoneLevelOfRank]
    have hg : ∀ n : ℤ, -(k + 1) + (m : ℤ) ≤ n → g n = 1 := fun n hn ↦ by
      dsimp only [g]; rw [EventuallyMonotoneZ.step_apply, ite_eq_left (by omega)]
    rw [EventuallyMonotoneZ.rank_zeroBlock 1 hg, EventuallyMonotoneZ.rank_step]; omega
  have hinj : Function.Injective φ := fun m₁ m₂ hm ↦ by
    by_contra hne
    have hval1 : φ m₁ (-(k + 1) + (m₁ : ℤ)) = 0 :=
      EventuallyMonotoneZ.zeroBlock_apply_self_of_pos g _ zero_lt_one
    have hval2 : φ m₂ (-(k + 1) + (m₁ : ℤ)) = 1 := by
      dsimp only [φ, g]
      rw [EventuallyMonotoneZ.zeroBlock_apply, ite_eq_right (by omega),
        EventuallyMonotoneZ.step_apply, ite_eq_left (by omega)]
    rw [hm] at hval1; exact absurd (hval1.symm.trans hval2) (by decide)
  exact Set.infinite_of_injective_forall_mem hinj hmem

/-- Every rank fiber `Order.monotoneLevelOfRank k` is a level of $\mathrm{Mon}(\mathbb{Z})$. -/
theorem isMonotoneLevel_monotoneLevelOfRank (k : ℤ) : IsMonotoneLevel (monotoneLevelOfRank k) := by
  refine ⟨fun f hf g hg ↦ ?_, fun S hS hsub f hf ↦ ?_⟩
  · rw [EventuallyMonotoneZ.relSum_eq_rank_sub_rank, hf, hg, sub_self]
  · have h0 := hS f hf (EventuallyMonotoneZ.step k) (hsub (by simp))
    rw [EventuallyMonotoneZ.relSum_eq_rank_sub_rank, EventuallyMonotoneZ.rank_step] at h0
    rw [mem_monotoneLevelOfRank]; omega

/-- Level characterization: $L$ is a monotone level iff $L = \mathcal{L}_k$ for some $k \in
\mathbb{Z}$. -/
theorem isMonotoneLevel_iff_exists_rank {L : Set EventuallyMonotoneZ} :
    IsMonotoneLevel L ↔ ∃ k : ℤ, L = monotoneLevelOfRank k := by
  refine ⟨fun hL ↦ ?_, ?_⟩
  · have hne : L.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; subst hempty
      have hsub := hL.2 (isMonotoneLevel_monotoneLevelOfRank 0).1 (Set.empty_subset _)
      exact Set.notMem_empty _
        (hsub (by simp : EventuallyMonotoneZ.baseStep ∈ monotoneLevelOfRank 0))
    obtain ⟨f₀, hf₀⟩ := hne
    have hsub : L ⊆ monotoneLevelOfRank f₀.rank := fun f hf ↦ by
      have h0 := hL.1 f hf f₀ hf₀
      rw [EventuallyMonotoneZ.relSum_eq_rank_sub_rank] at h0; rw [mem_monotoneLevelOfRank]; omega
    exact ⟨f₀.rank, Set.Subset.antisymm hsub
      (hL.2 (isMonotoneLevel_monotoneLevelOfRank f₀.rank).1 hsub)⟩
  · rintro ⟨k, rfl⟩; exact isMonotoneLevel_monotoneLevelOfRank k

/-- Every level of $\mathrm{Mon}(\mathbb{Z})$ is an antichain. -/
theorem IsMonotoneLevel.isAntichain {L : Set EventuallyMonotoneZ} (hL : IsMonotoneLevel L) :
    IsAntichain (· ≤ ·) L := fun f hf g hg hne hle ↦ by
  have hpos := EventuallyMonotoneZ.relSum_pos_of_lt (lt_of_le_of_ne hle hne)
  have h0 := hL.1 g hg f hf; omega

/-- Every level of $\mathrm{Mon}(\mathbb{Z})$ is nonempty. -/
theorem IsMonotoneLevel.nonempty {L : Set EventuallyMonotoneZ} (hL : IsMonotoneLevel L) :
    L.Nonempty := by
  obtain ⟨k, rfl⟩ := isMonotoneLevel_iff_exists_rank.mp hL; exact monotoneLevelOfRank_nonempty k

/-- Every level of $\mathrm{Mon}(\mathbb{Z})$ is infinite. -/
theorem IsMonotoneLevel.infinite {L : Set EventuallyMonotoneZ} (hL : IsMonotoneLevel L) :
    L.Infinite := by
  obtain ⟨k, rfl⟩ := isMonotoneLevel_iff_exists_rank.mp hL; exact monotoneLevelOfRank_infinite k

/-- Order-reversal duality maps $\mathcal{L}_k$ onto $\mathcal{L}_{-k - 1}$. -/
@[simp] theorem image_dualIso_monotoneLevelOfRank (k : ℤ) :
    (fun f ↦ EventuallyMonotoneZ.dualIso (OrderDual.toDual f)) '' monotoneLevelOfRank k =
      monotoneLevelOfRank (-k - 1) := by
  ext g; simp only [Set.mem_image, mem_monotoneLevelOfRank]
  refine ⟨fun ⟨f, hfk, hfg⟩ ↦ by rw [← hfg, EventuallyMonotoneZ.rank_dualIso, hfk], fun hg ↦
    ⟨EventuallyMonotoneZ.dualIso (OrderDual.toDual g), ?_,
      EventuallyMonotoneZ.dualIso_toDual_involutive g⟩⟩
  rw [EventuallyMonotoneZ.rank_dualIso, hg]; omega

/-- Order-reversal duality preserves monotone levels of $\mathrm{Mon}(\mathbb{Z})$. -/
theorem IsMonotoneLevel.image_dualIso {L : Set EventuallyMonotoneZ} (hL : IsMonotoneLevel L) :
    IsMonotoneLevel ((fun f ↦ EventuallyMonotoneZ.dualIso (OrderDual.toDual f)) '' L) := by
  obtain ⟨k, rfl⟩ := isMonotoneLevel_iff_exists_rank.mp hL
  rw [image_dualIso_monotoneLevelOfRank]; exact isMonotoneLevel_monotoneLevelOfRank (-k - 1)

end MonotoneLevels

section MonotoneLevelEx

/-- The monotone level extremal invariant $l(P)$: maximum number of distinct levels of
$\mathrm{Mon}(\mathbb{Z})$ whose union is $P$-free. -/
noncomputable def monotoneLevelEx (P : Type*) [Preorder P] : ℕ :=
  sSup (Finset.card '' {𝒞 : Finset (Set EventuallyMonotoneZ) |
    (∀ L ∈ 𝒞, IsMonotoneLevel L) ∧ (⋃ L ∈ 𝒞, L).IsPosetFree P})

/-- Definitional unfolding of `Order.monotoneLevelEx`. -/
theorem monotoneLevelEx_def (P : Type*) [Preorder P] :
    monotoneLevelEx P = sSup (Finset.card '' {𝒞 : Finset (Set EventuallyMonotoneZ) |
      (∀ L ∈ 𝒞, IsMonotoneLevel L) ∧ (⋃ L ∈ 𝒞, L).IsPosetFree P}) := rfl

private theorem card_monotoneLevel_le_card_sub_one {P : Type*} [PartialOrder P] [Fintype P]
    {𝒞 : Finset (Set EventuallyMonotoneZ)} (hL : ∀ L ∈ 𝒞, IsMonotoneLevel L)
    (hfree : (⋃ L ∈ 𝒞, L).IsPosetFree P) : #𝒞 ≤ Fintype.card P - 1 := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact False.elim (Set.not_isPosetFree_of_isEmpty P (⋃ L ∈ 𝒞, L) hfree)
  · have hpos : 0 < Fintype.card P := Fintype.card_pos
    by_contra! hgt; have hge : Fintype.card P ≤ #𝒞 := by omega
    classical
    let rkOf : {L : Set EventuallyMonotoneZ // L ∈ 𝒞} → ℤ :=
      fun L ↦ (isMonotoneLevel_iff_exists_rank.mp (hL L.val L.property)).choose
    have hrk_spec : ∀ L : {L // L ∈ 𝒞}, L.val = monotoneLevelOfRank (rkOf L) :=
      fun L ↦ (isMonotoneLevel_iff_exists_rank.mp (hL L.val L.property)).choose_spec
    have hrk_inj : Function.Injective rkOf := fun L₁ L₂ heq ↦
      Subtype.ext ((hrk_spec L₁).trans (heq ▸ (hrk_spec L₂).symm))
    let K : Finset ℤ := 𝒞.attach.image rkOf
    have hK_card : Fintype.card P ≤ #K := by
      rwa [Finset.card_image_of_injective _ hrk_inj, Finset.card_attach]
    let emb : Fin (Fintype.card P) ↪o ℤ :=
      (Fin.castLEOrderEmb hK_card).trans (K.orderEmbOfFin rfl)
    obtain ⟨e, he⟩ := Equiv.exists_isLinearExtension P
    let φ : P → EventuallyMonotoneZ := fun x ↦ EventuallyMonotoneZ.step (emb (e.symm x))
    obtain ⟨x, hx⟩ := Set.isPosetFree_iff.mp hfree φ
      (EventuallyMonotoneZ.step_injective.comp (emb.injective.comp e.symm.injective))
      (EventuallyMonotoneZ.step_mono.comp
        (emb.monotone.comp (Equiv.isLinearExtension_iff_monotone_symm.mp he)))
    obtain ⟨L, _, hLrk⟩ :=
      Finset.mem_image.mp (K.orderEmbOfFin_mem rfl (Fin.castLE hK_card (e.symm x)))
    exact hx <| Set.mem_biUnion L.property <| by
      rw [hrk_spec L, mem_monotoneLevelOfRank]; simp [φ, emb, hLrk]

/-- Admissible level-collection cardinalities are bounded above for finite posets. -/
theorem bddAbove_image_card_monotoneLevel_isPosetFree (P : Type*)
    [PartialOrder P] [Finite P] :
    BddAbove (Finset.card '' {𝒞 : Finset (Set EventuallyMonotoneZ) |
      (∀ L ∈ 𝒞, IsMonotoneLevel L) ∧ (⋃ L ∈ 𝒞, L).IsPosetFree P}) := by
  cases nonempty_fintype P
  exact ⟨Fintype.card P - 1, fun _ ⟨_, ⟨hL, hfree⟩, hcard⟩ ↦
    hcard ▸ card_monotoneLevel_le_card_sub_one hL hfree⟩

/-- Nonemptiness of admissible level-collection cardinalities when $P$ is nonempty. -/
theorem nonempty_image_card_monotoneLevel_isPosetFree (P : Type*) [Preorder P] [Nonempty P] :
    (Finset.card '' {𝒞 : Finset (Set EventuallyMonotoneZ) |
      (∀ L ∈ 𝒞, IsMonotoneLevel L) ∧ (⋃ L ∈ 𝒞, L).IsPosetFree P}).Nonempty :=
  ⟨0, ∅, ⟨fun _ h ↦ False.elim (notMem_empty _ h), by simp⟩, card_empty⟩

/-- When $P$ is empty, no set is $P$-free and $l(P) = 0$. -/
@[simp, grind =] theorem monotoneLevelEx_of_isEmpty (P : Type*) [Preorder P] [IsEmpty P] :
    monotoneLevelEx P = 0 := by
  have hempty : Finset.card '' {𝒞 : Finset (Set EventuallyMonotoneZ) |
      (∀ L ∈ 𝒞, IsMonotoneLevel L) ∧ (⋃ L ∈ 𝒞, L).IsPosetFree P} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨𝒞, ⟨_, hfree⟩, _⟩ ↦
      Set.not_isPosetFree_of_isEmpty P (⋃ L ∈ 𝒞, L) hfree
  rw [monotoneLevelEx, hempty, sSup_empty, Nat.bot_eq_zero]

/-- Attainment of $l(P)$ for any nonempty finite poset $P$. -/
theorem exists_monotoneLevel_isPosetFree_card_eq (P : Type*)
    [PartialOrder P] [Finite P] [Nonempty P] :
    ∃ 𝒞 : Finset (Set EventuallyMonotoneZ),
      (∀ L ∈ 𝒞, IsMonotoneLevel L) ∧ (⋃ L ∈ 𝒞, L).IsPosetFree P ∧ #𝒞 = monotoneLevelEx P := by
  obtain ⟨𝒞, ⟨hL, hfree⟩, hcard⟩ := Nat.sSup_mem
    (nonempty_image_card_monotoneLevel_isPosetFree P)
    (bddAbove_image_card_monotoneLevel_isPosetFree P)
  exact ⟨𝒞, hL, hfree, hcard⟩

/-- Any $P$-free finite collection of levels for a finite poset $P$ has size $\le l(P)$. -/
theorem card_le_monotoneLevelEx {P : Type*} [PartialOrder P] [Finite P]
    {𝒞 : Finset (Set EventuallyMonotoneZ)} (hL : ∀ L ∈ 𝒞, IsMonotoneLevel L)
    (hfree : (⋃ L ∈ 𝒞, L).IsPosetFree P) : #𝒞 ≤ monotoneLevelEx P :=
  le_csSup (bddAbove_image_card_monotoneLevel_isPosetFree P) ⟨𝒞, ⟨hL, hfree⟩, rfl⟩

/-- Universal upper-bound principle for `Order.monotoneLevelEx`. -/
theorem monotoneLevelEx_le {P : Type*} [Preorder P] {m : ℕ}
    (h : ∀ 𝒞 : Finset (Set EventuallyMonotoneZ),
      (∀ L ∈ 𝒞, IsMonotoneLevel L) → (⋃ L ∈ 𝒞, L).IsPosetFree P → #𝒞 ≤ m) :
    monotoneLevelEx P ≤ m := by
  let S := Finset.card '' {𝒞 : Finset (Set EventuallyMonotoneZ) |
    (∀ L ∈ 𝒞, IsMonotoneLevel L) ∧ (⋃ L ∈ 𝒞, L).IsPosetFree P}
  rcases S.eq_empty_or_nonempty with hempty | hne
  · change sSup S ≤ m; rw [hempty, sSup_empty, Nat.bot_eq_zero]; exact Nat.zero_le m
  · exact csSup_le hne fun _ ⟨𝒞, ⟨hL, hfree⟩, hcard⟩ ↦ hcard ▸ h 𝒞 hL hfree

/-- Sharp general cardinality bound: for every nonempty finite poset $P$, $l(P) < |P|$. -/
theorem monotoneLevelEx_lt_card (P : Type*) [PartialOrder P] [Fintype P] [Nonempty P] :
    monotoneLevelEx P < Fintype.card P := by
  have hpos : 0 < Fintype.card P := Fintype.card_pos
  have hle : monotoneLevelEx P ≤ Fintype.card P - 1 :=
    monotoneLevelEx_le fun _ hL hfree ↦ card_monotoneLevel_le_card_sub_one hL hfree
  omega

/-- Invariance of `Order.monotoneLevelEx` under order isomorphisms of $P$. -/
theorem monotoneLevelEx_congr {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂] (e : P₁ ≃o P₂) :
    monotoneLevelEx P₁ = monotoneLevelEx P₂ := by
  simp only [monotoneLevelEx, Set.isPosetFree_congr_poset e]

/-- Monotonicity of `Order.monotoneLevelEx` under weak subposet inclusion into a finite poset. -/
theorem monotoneLevelEx_mono_poset {P₁ P₂ : Type*} [Preorder P₁] [PartialOrder P₂] [Finite P₂]
    (hP : IsWeakSubposet P₁ P₂) : monotoneLevelEx P₁ ≤ monotoneLevelEx P₂ :=
  monotoneLevelEx_le fun _ hL hfree ↦ card_le_monotoneLevelEx hL (hfree.mono_poset hP)

private lemma isPosetFree_image_dualIso_iff {P : Type*} [Preorder P]
    (s : Set EventuallyMonotoneZ) :
    ((fun f ↦ EventuallyMonotoneZ.dualIso (OrderDual.toDual f)) '' s).IsPosetFree P ↔
      s.IsPosetFree Pᵒᵈ := by
  rw [(Set.image_image EventuallyMonotoneZ.dualIso OrderDual.toDual s).symm,
    Set.isPosetFree_image_orderIso EventuallyMonotoneZ.dualIso,
    Set.isPosetFree_iff, Set.isPosetFree_iff]
  refine ⟨fun h f hf_inj hf_mono ↦ ?_, fun h f hf_inj hf_mono ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (OrderDual.toDual ∘ f ∘ OrderDual.toDual)
      (OrderDual.toDual.injective.comp (hf_inj.comp OrderDual.toDual.injective))
      (fun _ _ hab ↦ OrderDual.toDual_le_toDual.mpr (hf_mono (OrderDual.toDual_le_toDual.mpr hab)))
    exact ⟨OrderDual.toDual x, fun hmem ↦ hx (Set.mem_image_of_mem _ hmem)⟩
  · obtain ⟨x, hx⟩ := h (OrderDual.ofDual ∘ f ∘ OrderDual.ofDual)
      (OrderDual.ofDual.injective.comp (hf_inj.comp OrderDual.ofDual.injective))
      (fun _ _ hab ↦ OrderDual.ofDual_le_ofDual.mpr (hf_mono (OrderDual.ofDual_le_ofDual.mpr hab)))
    refine ⟨OrderDual.ofDual x, fun ⟨y, hy, hy_eq⟩ ↦ hx ?_⟩; simpa [← hy_eq] using hy

private lemma mem_image_card_monotoneLevel_dual_imp {P : Type*} [Preorder P] {m : ℕ}
    (hm : m ∈ Finset.card '' {𝒞 : Finset (Set EventuallyMonotoneZ) |
      (∀ L ∈ 𝒞, IsMonotoneLevel L) ∧ (⋃ L ∈ 𝒞, L).IsPosetFree Pᵒᵈ}) :
    m ∈ Finset.card '' {𝒞 : Finset (Set EventuallyMonotoneZ) |
      (∀ L ∈ 𝒞, IsMonotoneLevel L) ∧ (⋃ L ∈ 𝒞, L).IsPosetFree P} := by
  classical
  let ι : EventuallyMonotoneZ → EventuallyMonotoneZ :=
    fun f ↦ EventuallyMonotoneZ.dualIso (OrderDual.toDual f)
  have hι_inv : Function.Involutive ι := EventuallyMonotoneZ.dualIso_toDual_involutive
  obtain ⟨𝒞, ⟨hL, hfree⟩, rfl⟩ := hm
  refine ⟨𝒞.image (fun L ↦ ι '' L), ⟨fun L' hL' ↦ ?_, ?_⟩,
    Finset.card_image_of_injective _ (Set.image_injective.mpr hι_inv.injective)⟩
  · obtain ⟨L, hL𝒞, rfl⟩ := Finset.mem_image.mp hL'; exact (hL L hL𝒞).image_dualIso
  · have hunion : (⋃ L' ∈ 𝒞.image (fun L ↦ ι '' L), L') = ι '' (⋃ L ∈ 𝒞, L) := by
      ext g; refine ⟨fun hg ↦ ?_, ?_⟩
      · obtain ⟨L', hL', hgL'⟩ := Set.mem_iUnion₂.mp hg
        obtain ⟨L, hL𝒞, rfl⟩ := Finset.mem_image.mp hL'
        obtain ⟨f, hfL, rfl⟩ := hgL'; exact ⟨f, Set.mem_biUnion hL𝒞 hfL, rfl⟩
      · rintro ⟨f, hf, rfl⟩; obtain ⟨L, hL𝒞, hfL⟩ := Set.mem_iUnion₂.mp hf
        exact Set.mem_biUnion (Finset.mem_image_of_mem _ hL𝒞) ⟨f, hfL, rfl⟩
    rw [hunion]; exact (isPosetFree_image_dualIso_iff _).mpr hfree

/-- Order-duality invariance of `Order.monotoneLevelEx`: $l(P^{\mathrm{op}}) = l(P)$. -/
@[simp] theorem monotoneLevelEx_dual (P : Type*) [Preorder P] :
    monotoneLevelEx Pᵒᵈ = monotoneLevelEx P := by
  have hset :
      Finset.card '' {𝒞 : Finset (Set EventuallyMonotoneZ) |
        (∀ L ∈ 𝒞, IsMonotoneLevel L) ∧ (⋃ L ∈ 𝒞, L).IsPosetFree Pᵒᵈ} =
      Finset.card '' {𝒞 : Finset (Set EventuallyMonotoneZ) |
        (∀ L ∈ 𝒞, IsMonotoneLevel L) ∧ (⋃ L ∈ 𝒞, L).IsPosetFree P} := by
    ext m; refine ⟨mem_image_card_monotoneLevel_dual_imp, fun hm ↦ ?_⟩
    apply mem_image_card_monotoneLevel_dual_imp (P := Pᵒᵈ)
    simpa only [Set.isPosetFree_congr_poset (OrderIso.dualDual P)] using hm
  rw [monotoneLevelEx, monotoneLevelEx, hset]

/-- Every one-element preorder $P$ satisfies $l(P) = 0$. -/
@[simp, grind =] theorem monotoneLevelEx_unique (P : Type*) [Preorder P] [Unique P] :
    monotoneLevelEx P = 0 := by
  refine Nat.eq_zero_of_le_zero (monotoneLevelEx_le fun 𝒞 hL hfree ↦ ?_)
  by_contra! hpos
  obtain ⟨L, hL𝒞⟩ := Finset.card_pos.mp hpos; obtain ⟨g, hg⟩ := (hL L hL𝒞).nonempty
  obtain ⟨_, hx⟩ := Set.isPosetFree_iff.mp hfree (fun _ ↦ g)
    (fun a b _ ↦ Subsingleton.elim a b) (fun _ _ _ ↦ le_rfl)
  exact hx (Set.mem_biUnion hL𝒞 hg)

/-- Exact evaluation of $l(P)$ on finite chains: $l(\mathrm{Fin}\,(k + 1)) = k$. -/
theorem monotoneLevelEx_fin_succ (k : ℕ) : monotoneLevelEx (Fin (k + 1)) = k := by
  have hlt := monotoneLevelEx_lt_card (Fin (k + 1)); rw [Fintype.card_fin] at hlt
  refine le_antisymm (by omega) ?_
  classical
  let 𝒞 : Finset (Set EventuallyMonotoneZ) :=
    (Finset.range k).image fun i : ℕ ↦ monotoneLevelOfRank (i : ℤ)
  have hcard : #𝒞 = k := by
    dsimp only [𝒞]
    rw [Finset.card_image_of_injective _ fun _ _ h ↦
      Nat.cast_injective (monotoneLevelOfRank_injective h), Finset.card_range]
  have hL : ∀ L ∈ 𝒞, IsMonotoneLevel L := fun L hL𝒞 ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL𝒞; exact isMonotoneLevel_monotoneLevelOfRank (i : ℤ)
  have hfree : (⋃ L ∈ 𝒞, L).IsPosetFree (Fin (k + 1)) := by
    rw [Set.isPosetFree_iff]; intro f hf_inj hf_mono; by_contra! hmem
    have hrk_strict : StrictMono (fun j : Fin (k + 1) ↦ (f j).rank) :=
      EventuallyMonotoneZ.rank_strictMono.comp
        fun i j hij ↦ lt_of_le_of_ne (hf_mono hij.le) (hf_inj.ne hij.ne)
    have hrk_mem : ∀ j : Fin (k + 1),
        (f j).rank ∈ (Finset.range k).image (Nat.cast : ℕ → ℤ) := fun j ↦ by
      obtain ⟨L, hL𝒞, hfj⟩ := Set.mem_iUnion₂.mp (hmem j)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hL𝒞
      rw [mem_monotoneLevelOfRank] at hfj; exact hfj ▸ Finset.mem_image_of_mem _ hi
    have hle := Fintype.card_le_of_injective
      (fun j : Fin (k + 1) ↦ (⟨(f j).rank, hrk_mem j⟩ : (Finset.range k).image (Nat.cast : ℕ → ℤ)))
      fun _ _ h ↦ hrk_strict.injective (congrArg Subtype.val h)
    have himg_le : #((Finset.range k).image (Nat.cast : ℕ → ℤ)) ≤ k :=
      Finset.card_image_le.trans_eq (Finset.card_range k)
    simp only [Fintype.card_fin, Fintype.card_coe] at hle; omega
  exact hcard.symm.trans_le (card_le_monotoneLevelEx hL hfree)

/-- Exact evaluation of $l(P)$ on finite antichains: $l(P) = 0$. -/
theorem monotoneLevelEx_eq_zero_of_isAntichain {P : Type*} [PartialOrder P] [Finite P]
    (hanti : IsAntichain (· ≤ ·) (Set.univ : Set P)) : monotoneLevelEx P = 0 := by
  cases nonempty_fintype P
  rcases isEmpty_or_nonempty P with hE | hNE
  · exact monotoneLevelEx_of_isEmpty P
  · refine Nat.eq_zero_of_le_zero (monotoneLevelEx_le fun 𝒞 hL hfree ↦ ?_)
    by_contra! hpos; obtain ⟨L, hL𝒞⟩ := Finset.card_pos.mp hpos
    have : Infinite L := (hL L hL𝒞).infinite.to_subtype
    let emb : P ↪ L := (Fintype.equivFin P).toEmbedding.trans
      (Fin.valEmbedding.trans (Infinite.natEmbedding L))
    obtain ⟨x, hx⟩ := Set.isPosetFree_iff.mp hfree (fun x ↦ (emb x).val)
      (Subtype.val_injective.comp emb.injective) fun x y hxy ↦ by
        by_cases hne : x = y
        · subst hne; exact le_rfl
        · exact False.elim (hanti trivial trivial hne hxy)
    exact hx (Set.mem_biUnion hL𝒞 (emb x).property)

end MonotoneLevelEx

end Order

namespace Finset

section BukhConjecture

/-- Every one-element preorder $P$ satisfies $\mathrm{ex}(n, P) = 0$ for all $n \in \mathbb{N}$. -/
@[simp, grind =] theorem posetEx_unique (n : ℕ) (P : Type*) [Preorder P] [Unique P] :
    posetEx n P = 0 := by
  refine Nat.eq_zero_of_le_zero (posetEx_le fun ℱ hℱ ↦ ?_)
  by_contra! hpos; obtain ⟨A, hA⟩ := Finset.card_pos.mp hpos
  obtain ⟨_, hx⟩ := Set.isPosetFree_iff.mp hℱ (fun _ ↦ A)
    (fun a b _ ↦ Subsingleton.elim a b) (fun _ _ _ ↦ le_rfl)
  exact hx hA

/-- A preorder $P$ satisfies Bukh's middle-levels poset asymptotic if
$\mathrm{ex}(n, P) - l(P)\binom{n}{\lfloor n / 2 \rfloor} =
O\bigl(\binom{n}{\lfloor n / 2 \rfloor} / n\bigr)$ as $n \to \infty$. -/
def SatisfiesBukhConjecture (P : Type*) [Preorder P] : Prop :=
  (fun n : ℕ ↦
    (posetEx n P : ℝ) - (Order.monotoneLevelEx P : ℝ) * (n.choose (n / 2) : ℝ)) =O[Filter.atTop]
    (fun n : ℕ ↦ (n.choose (n / 2) : ℝ) / (n : ℝ))

/-- Definitional unfolding of `Finset.SatisfiesBukhConjecture`. -/
theorem satisfiesBukhConjecture_def (P : Type*) [Preorder P] :
    SatisfiesBukhConjecture P =
      ((fun n : ℕ ↦
        (posetEx n P : ℝ) - (Order.monotoneLevelEx P : ℝ) * (n.choose (n / 2) : ℝ))
          =O[Filter.atTop] (fun n : ℕ ↦ (n.choose (n / 2) : ℝ) / (n : ℝ))) := rfl

@[simp, grind =] lemma satisfiesBukhConjecture_iff (P : Type*) [Preorder P] :
    SatisfiesBukhConjecture P ↔
      (fun n : ℕ ↦
        (posetEx n P : ℝ) - (Order.monotoneLevelEx P : ℝ) * (n.choose (n / 2) : ℝ))
          =O[Filter.atTop] (fun n : ℕ ↦ (n.choose (n / 2) : ℝ) / (n : ℝ)) := Iff.rfl

/-- Invariance of `Finset.SatisfiesBukhConjecture` under order isomorphisms of $P$. -/
theorem satisfiesBukhConjecture_congr {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂]
    (e : P₁ ≃o P₂) : SatisfiesBukhConjecture P₁ ↔ SatisfiesBukhConjecture P₂ := by
  simp only [SatisfiesBukhConjecture, posetEx_congr _ e, Order.monotoneLevelEx_congr e]

/-- Order-duality invariance of `Finset.SatisfiesBukhConjecture`. -/
theorem satisfiesBukhConjecture_dual (P : Type*) [Preorder P] :
    SatisfiesBukhConjecture Pᵒᵈ ↔ SatisfiesBukhConjecture P := by
  simp only [SatisfiesBukhConjecture, posetEx_dual, Order.monotoneLevelEx_dual]

/-- Multiplicative $(1 + O(1 / n))$ reformulation whenever $l(P) \ge 1$. -/
theorem satisfiesBukhConjecture_iff_exists_mul_one_add {P : Type*} [Preorder P]
    (hl : 1 ≤ Order.monotoneLevelEx P) :
    SatisfiesBukhConjecture P ↔
      ∃ err : ℕ → ℝ, err =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) ∧
        ∀ n : ℕ, (posetEx n P : ℝ) =
          (Order.monotoneLevelEx P : ℝ) * (n.choose (n / 2) : ℝ) * (1 + err n) := by
  let L : ℝ := (Order.monotoneLevelEx P : ℝ)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (Nat.one_le_cast.mpr hl)
  have hB_pos : ∀ n : ℕ, 0 < (n.choose (n / 2) : ℝ) := fun n ↦
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  refine ⟨fun h ↦ ?_, ?_⟩
  · let err : ℕ → ℝ := fun n ↦
      ((posetEx n P : ℝ) - L * (n.choose (n / 2) : ℝ)) / (L * (n.choose (n / 2) : ℝ))
    refine ⟨err, ?_, fun n ↦ ?_⟩
    · obtain ⟨c, hc⟩ := h.bound
      refine Asymptotics.IsBigO.of_bound (c / L) (hc.mono fun n hn ↦ ?_)
      have hLB : 0 < L * (n.choose (n / 2) : ℝ) := mul_pos hL_pos (hB_pos n)
      rw [norm_div, Real.norm_of_nonneg hLB.le, div_le_iff₀ hLB]
      calc ‖(posetEx n P : ℝ) - L * (n.choose (n / 2) : ℝ)‖
          ≤ c * ‖(n.choose (n / 2) : ℝ) / (n : ℝ)‖ := hn
        _ = c / L * ‖1 / (n : ℝ)‖ * (L * (n.choose (n / 2) : ℝ)) := by
            rw [div_eq_mul_one_div (n.choose (n / 2) : ℝ), norm_mul,
              Real.norm_of_nonneg (hB_pos n).le]
            have hL_ne : L ≠ 0 := hL_pos.ne'; field_simp
    · have hLB_ne : L * (n.choose (n / 2) : ℝ) ≠ 0 := (mul_pos hL_pos (hB_pos n)).ne'
      change (posetEx n P : ℝ) = L * (n.choose (n / 2) : ℝ) * (1 + err n)
      rw [mul_add, mul_one, mul_div_cancel₀ _ hLB_ne]; ring
  · rintro ⟨err, herr, heq⟩; rw [satisfiesBukhConjecture_iff]; obtain ⟨c, hc⟩ := herr.bound
    refine Asymptotics.IsBigO.of_bound (L * c) (hc.mono fun n hn ↦ ?_)
    have hdiff : (posetEx n P : ℝ) - L * (n.choose (n / 2) : ℝ) =
        L * (n.choose (n / 2) : ℝ) * err n := by rw [heq n]; ring
    have hLB_nonneg : 0 ≤ L * (n.choose (n / 2) : ℝ) := (mul_pos hL_pos (hB_pos n)).le
    rw [hdiff, norm_mul, Real.norm_of_nonneg hLB_nonneg]
    calc L * (n.choose (n / 2) : ℝ) * ‖err n‖
        ≤ L * (n.choose (n / 2) : ℝ) * (c * ‖1 / (n : ℝ)‖) :=
          mul_le_mul_of_nonneg_left hn hLB_nonneg
      _ = L * c * ‖(n.choose (n / 2) : ℝ) / (n : ℝ)‖ := by
          rw [div_eq_mul_one_div (n.choose (n / 2) : ℝ), norm_mul,
            Real.norm_of_nonneg (hB_pos n).le]; ring

/-- Multiplicative $(1 + O(1 / n))$ equivalence in the singleton case $|P| = 1$. -/
theorem satisfiesBukhConjecture_iff_exists_mul_one_add_of_unique (P : Type*)
    [Preorder P] [Unique P] :
    SatisfiesBukhConjecture P ↔
      ∃ err : ℕ → ℝ, err =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) ∧
        ∀ n : ℕ, (posetEx n P : ℝ) =
          (Order.monotoneLevelEx P : ℝ) * (n.choose (n / 2) : ℝ) * (1 + err n) := by
  simp only [SatisfiesBukhConjecture, posetEx_unique, Order.monotoneLevelEx_unique, Nat.cast_zero,
    zero_mul, sub_zero]
  exact ⟨fun _ ↦ ⟨fun _ ↦ 0, Asymptotics.isBigO_zero _ _, fun _ ↦ trivial⟩,
    fun _ ↦ Asymptotics.isBigO_zero _ _⟩

/-- Every preorder satisfying Bukh's asymptotic has asymptotic poset density $\pi(P) = l(P)$. -/
theorem SatisfiesBukhConjecture.hasPosetAsymptoticDensity {P : Type*} [Preorder P]
    (h : SatisfiesBukhConjecture P) : HasPosetAsymptoticDensity P (Order.monotoneLevelEx P) := by
  rw [hasPosetAsymptoticDensity_iff_isLittleO]; refine h.trans_isLittleO ?_
  have hB_ne : ∀ n : ℕ, (n.choose (n / 2) : ℝ) ≠ 0 := fun n ↦
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.div_le_self n 2)).ne'
  rw [Asymptotics.isLittleO_iff_tendsto fun n hn ↦ absurd hn (hB_ne n)]
  have hfun : (fun n : ℕ ↦ ((n.choose (n / 2) : ℝ) / (n : ℝ)) / (n.choose (n / 2) : ℝ)) =
      fun n : ℕ ↦ 1 / (n : ℝ) := by ext n; rw [div_right_comm, div_self (hB_ne n)]
  rw [hfun]; exact tendsto_one_div_atTop_nhds_zero_nat

/-- **Bukh's Middle-Levels Poset Conjecture** (Boris Bukh, "Set families with a forbidden
subposet", *Electron. J. Combin.* 16(1) (2009), #R142): for every nonempty finite poset $P$,
$\mathrm{ex}(n, P) - l(P)\binom{n}{\lfloor n / 2 \rfloor} =
O\bigl(\binom{n}{\lfloor n / 2 \rfloor} / n\bigr)$ as $n \to \infty$, where $l(P)$ is the maximum
number of levels in $\mathrm{Mon}(\mathbb{Z})$ whose union is $P$-free. -/
def BukhPosetConjecture : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [Nonempty P], SatisfiesBukhConjecture P

/-- Definitional unfolding of `Finset.BukhPosetConjecture`. -/
theorem bukhPosetConjecture_def :
    BukhPosetConjecture =
      (∀ (P : Type) [PartialOrder P] [Fintype P] [Nonempty P], SatisfiesBukhConjecture P) := rfl

/-- Expanded characterization of `Finset.BukhPosetConjecture`. -/
theorem bukhPosetConjecture_iff :
    BukhPosetConjecture ↔
      ∀ (P : Type) [PartialOrder P] [Fintype P] [Nonempty P],
        (fun n : ℕ ↦
          (posetEx n P : ℝ) - (Order.monotoneLevelEx P : ℝ) * (n.choose (n / 2) : ℝ))
            =O[Filter.atTop] (fun n : ℕ ↦ (n.choose (n / 2) : ℝ) / (n : ℝ)) := Iff.rfl

/-- Universe-polymorphic transfer of `Finset.BukhPosetConjecture` to any nonempty finite poset
$P$. -/
theorem BukhPosetConjecture.satisfiesBukhConjecture (h : BukhPosetConjecture)
    (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] : SatisfiesBukhConjecture P := by
  cases nonempty_fintype P
  let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let poFin : PartialOrder (Fin (Fintype.card P)) := PartialOrder.lift e.symm e.symm.injective
  let iso : @OrderIso P (Fin (Fintype.card P)) _ poFin.toLE :=
    @RelIso.mk P (Fin (Fintype.card P)) (· ≤ ·) poFin.le e fun {a b} ↦ by
      change e.symm (e a) ≤ e.symm (e b) ↔ a ≤ b; simp
  exact (@satisfiesBukhConjecture_congr P (Fin (Fintype.card P)) _ poFin.toPreorder iso).mpr
    (@h (Fin (Fintype.card P)) poFin inferInstance ⟨e (Classical.arbitrary P)⟩)

/-- Conditional on `Finset.BukhPosetConjecture`, every nonempty finite poset $P$ has asymptotic
poset density $\pi(P) = l(P)$. -/
theorem BukhPosetConjecture.hasPosetAsymptoticDensity (h : BukhPosetConjecture)
    (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] :
    HasPosetAsymptoticDensity P (Order.monotoneLevelEx P) :=
  (h.satisfiesBukhConjecture P).hasPosetAsymptoticDensity

/-- **Unconditional Finite Antichain Case**: every finite antichain poset $P$ satisfies Bukh's
middle-levels poset asymptotic. -/
theorem satisfiesBukhConjecture_of_isAntichain {P : Type*} [PartialOrder P] [Finite P]
    (hanti : IsAntichain (· ≤ ·) (Set.univ : Set P)) : SatisfiesBukhConjecture P := by
  cases nonempty_fintype P
  rw [satisfiesBukhConjecture_iff, Order.monotoneLevelEx_eq_zero_of_isAntichain hanti,
    Nat.cast_zero]; simp_rw [zero_mul, sub_zero]
  have hex_le : ∀ n : ℕ, posetEx n P ≤ Fintype.card P := fun n ↦ by
    rcases isEmpty_or_nonempty P with hE | hNE
    · simp
    · refine posetEx_le fun ℱ hℱ ↦ ?_
      by_contra! hgt; have hgt' : Fintype.card P < Fintype.card ℱ := by simpa using hgt
      let emb : P ↪ ℱ := (Fintype.equivFin P).toEmbedding.trans
        ((Fin.castLEEmb hgt'.le).trans (Fintype.equivFin ℱ).symm.toEmbedding)
      obtain ⟨x, hx⟩ := Set.isPosetFree_iff.mp hℱ (fun x ↦ (emb x).val)
        (Subtype.val_injective.comp emb.injective) fun x y hxy ↦ by
          by_cases hne : x = y
          · subst hne; exact le_rfl
          · exact False.elim (hanti trivial trivial hne hxy)
      exact hx (emb x).property
  refine Asymptotics.IsBigO.of_bound (Fintype.card P : ℝ) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1_le : (1 : ℝ) ≤ (n.choose (n / 2) : ℝ) / (n : ℝ) := by
    rw [one_le_div (Nat.cast_pos.mpr hn)]
    exact_mod_cast (Nat.choose_one_right n).symm.trans_le (Nat.choose_le_middle 1 n)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  calc (posetEx n P : ℝ) ≤ (Fintype.card P : ℝ) * 1 := by rw [mul_one]; exact_mod_cast hex_le n
    _ ≤ (Fintype.card P : ℝ) * ((n.choose (n / 2) : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h1_le (Nat.cast_nonneg _)

private lemma choose_middle_sub_step_le {n k j : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 4 ≤ n)
    (hj_low : n / 2 - k ≤ j) (hj_lt : j < n / 2) :
    ((n.choose (j + 1) : ℝ) - (n.choose j : ℝ)) * (n : ℝ) ≤
      (8 * (k : ℝ)) * (n.choose (n / 2) : ℝ) := by
  have hrec : (n.choose j : ℝ) * ((n : ℝ) - (j : ℝ)) = (n.choose (j + 1) : ℝ) * ((j : ℝ) + 1) := by
    have : (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) = (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.choose_succ_right_eq n j).symm
    simpa [Nat.cast_sub (by omega : j ≤ n)] using this
  have hstep_id : ((n.choose (j + 1) : ℝ) - (n.choose j : ℝ)) * ((j : ℝ) + 1) =
      (n.choose j : ℝ) * ((n : ℝ) - 2 * (j : ℝ) - 1) := by linear_combination -hrec
  have hdiff_nonneg : 0 ≤ (n.choose (j + 1) : ℝ) - (n.choose j : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast Nat.choose_le_succ_of_lt_half_left hj_lt)
  have hn_le_4j : (n : ℝ) ≤ 4 * ((j : ℝ) + 1) := by exact_mod_cast (by omega : n ≤ 4 * (j + 1))
  have hgap_le : (n : ℝ) - 2 * (j : ℝ) - 1 ≤ 2 * (k : ℝ) := by
    have hnat : n ≤ 2 * j + 1 + 2 * k := by omega
    have hcast : (n : ℝ) ≤ 2 * (j : ℝ) + 1 + 2 * (k : ℝ) := by exact_mod_cast hnat
    linarith
  have hgap_nonneg : 0 ≤ (n : ℝ) - 2 * (j : ℝ) - 1 := by
    have hcast : 2 * (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * j + 1 ≤ n)
    linarith
  calc ((n.choose (j + 1) : ℝ) - (n.choose j : ℝ)) * (n : ℝ)
      ≤ ((n.choose (j + 1) : ℝ) - (n.choose j : ℝ)) * (4 * ((j : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hn_le_4j hdiff_nonneg
    _ = 4 * ((n.choose j : ℝ) * ((n : ℝ) - 2 * (j : ℝ) - 1)) := by rw [← hstep_id]; ring
    _ ≤ 4 * ((n.choose (n / 2) : ℝ) * (2 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast Nat.choose_le_middle j n)
          hgap_le hgap_nonneg (Nat.cast_nonneg _)) (by positivity)
    _ = (8 * (k : ℝ)) * (n.choose (n / 2) : ℝ) := by ring

private lemma choose_middle_sub_le {n k d : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 4 ≤ n) (hd : d ≤ k) :
    ((n.choose (n / 2) : ℝ) - (n.choose (n / 2 - d) : ℝ)) * (n : ℝ) ≤
      (d : ℝ) * ((8 * (k : ℝ)) * (n.choose (n / 2) : ℝ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsub_eq : n / 2 - d = (n / 2 - (d + 1)) + 1 := by omega
    have hstep := choose_middle_sub_step_le hk hn (j := n / 2 - (d + 1)) (by omega) (by omega)
    rw [← hsub_eq] at hstep
    calc ((n.choose (n / 2) : ℝ) - (n.choose (n / 2 - (d + 1)) : ℝ)) * (n : ℝ)
        = ((n.choose (n / 2) : ℝ) - (n.choose (n / 2 - d) : ℝ)) * (n : ℝ) +
            ((n.choose (n / 2 - d) : ℝ) - (n.choose (n / 2 - (d + 1)) : ℝ)) * (n : ℝ) := by ring
      _ ≤ (d : ℝ) * ((8 * (k : ℝ)) * (n.choose (n / 2) : ℝ)) +
            (8 * (k : ℝ)) * (n.choose (n / 2) : ℝ) :=
          add_le_add (ih (Nat.lt_of_succ_le hd).le) hstep
      _ = ((d + 1 : ℕ) : ℝ) * ((8 * (k : ℝ)) * (n.choose (n / 2) : ℝ)) := by push_cast; ring

/-- **Unconditional Finite Chain Case**: for every $k \in \mathbb{N}$, the $(k + 1)$-element chain
`Fin (k + 1)` satisfies Bukh's middle-levels poset asymptotic. -/
theorem satisfiesBukhConjecture_fin_succ (k : ℕ) : SatisfiesBukhConjecture (Fin (k + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact satisfiesBukhConjecture_of_isAntichain fun _ _ _ _ hne _ ↦ absurd (Fin.ext (by omega)) hne
  · rw [satisfiesBukhConjecture_iff, Order.monotoneLevelEx_fin_succ]
    refine Asymptotics.IsBigO.of_bound (8 * (k : ℝ) ^ 3) ?_
    filter_upwards [eventually_ge_atTop (4 * k + 4)] with n hn
    have hk_le : k ≤ n + 1 := by omega
    have hcard_M : #(middleLayerIndices n k) = k := by
      rw [card_middleLayerIndices, min_eq_left hk_le]
    have hsum_le : posetEx n (Fin (k + 1)) ≤ k * n.choose (n / 2) := by
      rw [posetEx_fin_succ]
      calc ∑ r ∈ middleLayerIndices n k, n.choose r
          ≤ ∑ _r ∈ middleLayerIndices n k, n.choose (n / 2) :=
            Finset.sum_le_sum fun r _ ↦ Nat.choose_le_middle r n
        _ = k * n.choose (n / 2) := by rw [Finset.sum_const, hcard_M, smul_eq_mul]
    have hterm_le : ∀ r ∈ middleLayerIndices n k,
        ((n.choose (n / 2) : ℝ) - (n.choose r : ℝ)) * (n : ℝ) ≤
          (8 * (k : ℝ) ^ 2) * (n.choose (n / 2) : ℝ) := fun r hr ↦ by
      rw [mem_middleLayerIndices, min_eq_left hk_le] at hr
      let s : ℕ := if r ≤ n / 2 then r else n - r
      have hs_choose : n.choose s = n.choose r := by
        dsimp only [s]
        split_ifs
        · rfl
        · exact Nat.choose_symm (by omega)
      have hs_le : s ≤ n / 2 := by dsimp only [s]; split_ifs <;> omega
      have hs_low : n / 2 - k ≤ s := by dsimp only [s]; split_ifs <;> omega
      have hd_le : n / 2 - s ≤ k := by omega
      have hbound := choose_middle_sub_le hk hn hd_le
      rw [show n / 2 - (n / 2 - s) = s by omega, hs_choose] at hbound
      calc ((n.choose (n / 2) : ℝ) - (n.choose r : ℝ)) * (n : ℝ)
          ≤ ((n / 2 - s : ℕ) : ℝ) * ((8 * (k : ℝ)) * (n.choose (n / 2) : ℝ)) := hbound
        _ ≤ (k : ℝ) * ((8 * (k : ℝ)) * (n.choose (n / 2) : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hd_le) (by positivity)
        _ = (8 * (k : ℝ) ^ 2) * (n.choose (n / 2) : ℝ) := by ring
    have hdiff_eq : (k : ℝ) * (n.choose (n / 2) : ℝ) - (posetEx n (Fin (k + 1)) : ℝ) =
        ∑ r ∈ middleLayerIndices n k, ((n.choose (n / 2) : ℝ) - (n.choose r : ℝ)) := by
      rw [posetEx_fin_succ, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const, hcard_M,
        nsmul_eq_mul]
    have hdiff_nonneg : 0 ≤ (k : ℝ) * (n.choose (n / 2) : ℝ) - (posetEx n (Fin (k + 1)) : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast hsum_le)
    rw [norm_sub_rev, Real.norm_of_nonneg hdiff_nonneg,
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
      mul_div_assoc', le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n)), hdiff_eq, Finset.sum_mul]
    calc ∑ r ∈ middleLayerIndices n k, ((n.choose (n / 2) : ℝ) - (n.choose r : ℝ)) * (n : ℝ)
        ≤ ∑ _r ∈ middleLayerIndices n k, (8 * (k : ℝ) ^ 2) * (n.choose (n / 2) : ℝ) :=
          Finset.sum_le_sum hterm_le
      _ = 8 * (k : ℝ) ^ 3 * (n.choose (n / 2) : ℝ) := by
          rw [Finset.sum_const, hcard_M, nsmul_eq_mul]; ring

end BukhConjecture

end Finset
