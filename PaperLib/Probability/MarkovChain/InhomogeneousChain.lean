module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Process.PathLaw.Filtration

import TauCeti.Probability.Kernel.Randomization

/-!
# Time-Inhomogeneous Discrete-Time Markov Chains

This module develops the path-space and process-level theory of time-inhomogeneous discrete-time
Markov chains with an arbitrary initial measure `ν : Measure α` and a sequence of Markov transition
kernels `κ : ℕ → Kernel α α` on a measurable state space `α`, extending `TauCeti`'s homogeneous
Markov chain foundation (`TauCeti.Probability.markovChainLaw`).

## Main declarations

* `PaperLib.ProbabilityTheory.inhomogStepKernel`, `PaperLib.ProbabilityTheory.inhomogMarkovLaw`:
  Ionescu–Tulcea history kernel and path law on `ℕ → α`, with marginal/prefix recursions
  (`inhomogMarkovLaw_map_eval_zero`, `inhomogMarkovLaw_map_prefix_succ_eq_compProd`,
  `inhomogMarkovLaw_map_pair_succ`, `inhomogMarkovLaw_map_eval_succ`), singleton product masses
  (`inhomogMarkovLaw_map_prefix_apply_singleton`, `inhomogMarkovLaw_prefixLaw_singleton`), and
  homogeneous coincidence (`inhomogMarkovLaw_const`).
* `PaperLib.ProbabilityTheory.Measure.eq_inhomogMarkovLaw`,
  `PaperLib.ProbabilityTheory.hasLaw_inhomogMarkovLaw_iff`,
  `PaperLib.ProbabilityTheory.hasLaw_inhomogMarkovLaw_iff_prefixLaw_singleton`: uniqueness and
  `HasLaw` characterizations.
* `PaperLib.ProbabilityTheory.inhomogMarkovLaw_inter_preimage_eval_succ`,
  `PaperLib.ProbabilityTheory.HasLaw.inhomogMarkov_inter_preimage_eval_succ`,
  `PaperLib.ProbabilityTheory.HasLaw.integrable_integral_succ_inhomogMarkov`,
  `PaperLib.ProbabilityTheory.HasLaw.condExp_comp_succ_inhomogMarkov`,
  `PaperLib.ProbabilityTheory.HasLaw.condExp_comp_succ_inhomogMarkov_of_bounded`,
  `PaperLib.ProbabilityTheory.HasLaw.condExp_indicator_succ_inhomogMarkov`: one-step Markov event
  and conditional expectation properties.
* `PaperLib.ProbabilityTheory.inhomogRandomizedChain`,
  `PaperLib.ProbabilityTheory.hasLaw_inhomogRandomizedChain_of_law`,
  `PaperLib.ProbabilityTheory.hasLaw_inhomogRandomizedChain`,
  `PaperLib.ProbabilityTheory.exists_uniform_inhomogRandomizedChain`,
  `PaperLib.ProbabilityTheory.inhomogMarkovLaw_map_comp`,
  `PaperLib.ProbabilityTheory.inhomogMarkovLaw_map_snd_eq`,
  `PaperLib.ProbabilityTheory.HasLaw.snd_inhomogMarkovLaw`: simulation and factor projections.
* `PaperLib.ProbabilityTheory.inhomogBoolKernel`,
  `PaperLib.ProbabilityTheory.inhomogBoolKernel_witness_nonconst_and_twoStep`,
  `PaperLib.ProbabilityTheory.inhomogHiddenInitMeasure`,
  `PaperLib.ProbabilityTheory.inhomogHiddenStepKernel`,
  `PaperLib.ProbabilityTheory.inhomogHiddenChain_snd_not_inhomogMarkovLaw`: `[Nontrivial]`
  witnesses.
-/

public section

noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory TauCeti.Probability

open scoped ENNReal

namespace PaperLib.ProbabilityTheory

section PathLaw

variable {α : Type*} [MeasurableSpace α]

private def iicEquivFin (n : ℕ) : (↥(Iic n) → α) ≃ᵐ (Fin (n + 1) → α) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ↥(Iic n) ↦ α)
    ((Iic n).orderIsoOfFin (k := n + 1) (by simp))).symm

private theorem coe_orderIsoIic_apply (n : ℕ) (i : Fin (n + 1)) :
    (((Iic n).orderIsoOfFin (k := n + 1) (by simp) i : ↥(Iic n)) : ℕ) = i := by
  rw [Finset.coe_orderIsoOfFin_apply]
  symm
  exact congrFun (Finset.orderEmbOfFin_unique (by simp)
    (fun j ↦ mem_Iic.2 (Nat.le_of_lt_succ j.isLt)) Fin.val_strictMono) i

@[simp]
private theorem iicEquivFin_apply (n : ℕ) (u : ↥(Iic n) → α) (i : Fin (n + 1)) :
    iicEquivFin (α := α) n u i = u ⟨i.val, mem_Iic.2 (Nat.lt_succ_iff.1 i.isLt)⟩ := by
  change u ((Iic n).orderIsoOfFin (k := n + 1) (by simp) i) = _
  congr 1; ext; exact coe_orderIsoIic_apply n i

/-- **One-step history kernel** of a time-inhomogeneous Markov chain: given a trajectory up to
time `n`, step by `κ n` from the state at time `n`. -/
def inhomogStepKernel (κ : ℕ → Kernel α α) (n : ℕ) : Kernel (Finset.Iic n → α) α :=
  (κ n).comap (fun u ↦ u ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.inhomogStepKernel`. -/
theorem inhomogStepKernel_def (κ : ℕ → Kernel α α) (n : ℕ) :
    inhomogStepKernel κ n =
      (κ n).comap (fun u ↦ u ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.inhomogStepKernel`. -/
@[simp]
theorem inhomogStepKernel_apply (κ : ℕ → Kernel α α) (n : ℕ) (u : Finset.Iic n → α) :
    inhomogStepKernel κ n u = κ n (u ⟨n, Finset.mem_Iic.2 le_rfl⟩) := by
  rfl

/-- If every transition kernel `κ n` is a Markov kernel, then `inhomogStepKernel κ n` is a Markov
kernel. -/
instance instIsMarkovKernelInhomogStepKernel (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)]
    (n : ℕ) : IsMarkovKernel (inhomogStepKernel κ n) :=
  inferInstanceAs (IsMarkovKernel ((κ n).comap _ _))

/-- **Path law of a time-inhomogeneous discrete-time Markov chain** with initial measure `ν` and
time-indexed Markov kernels `κ : ℕ → Kernel α α`, defined via `Kernel.trajMeasure`. -/
def inhomogMarkovLaw (ν : Measure α) (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)] :
    Measure (ℕ → α) := Kernel.trajMeasure (X := fun _ ↦ α) ν (inhomogStepKernel κ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.inhomogMarkovLaw`. -/
theorem inhomogMarkovLaw_def (ν : Measure α) (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)] :
    inhomogMarkovLaw ν κ = Kernel.trajMeasure (X := fun _ ↦ α) ν (inhomogStepKernel κ) := by
  rfl

variable (ν : Measure α) (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)]

/-- A probability initial measure yields a probability path law `inhomogMarkovLaw ν κ`. -/
instance instIsProbabilityMeasureInhomogMarkovLaw [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (inhomogMarkovLaw ν κ) :=
  inferInstanceAs (IsProbabilityMeasure (Kernel.trajMeasure _ _))

/-- A finite initial measure yields a finite path law `inhomogMarkovLaw ν κ`. -/
instance instIsFiniteMeasureInhomogMarkovLaw [IsFiniteMeasure ν] :
    IsFiniteMeasure (inhomogMarkovLaw ν κ) :=
  inferInstanceAs (IsFiniteMeasure (Kernel.trajMeasure _ _))

/-- An s-finite initial measure yields an s-finite path law `inhomogMarkovLaw ν κ`. -/
instance instSFiniteInhomogMarkovLaw [SFinite ν] : SFinite (inhomogMarkovLaw ν κ) :=
  inferInstanceAs (SFinite (Kernel.trajMeasure _ _))

private theorem inhomogMarkovLaw_map_frestrictLe_zero :
    (inhomogMarkovLaw ν κ).map (frestrictLe 0) =
      ν.map (MeasurableEquiv.piUnique fun _ : ↥(Iic (0 : ℕ)) ↦ α).symm := by
  rw [inhomogMarkovLaw_def, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]

/-- **Time-zero marginal of a time-inhomogeneous Markov chain**: the coordinate at time `0` has
distribution `ν`. -/
@[simp]
theorem inhomogMarkovLaw_map_eval_zero : (inhomogMarkovLaw ν κ).map (fun x ↦ x 0) = ν := by
  have hid : (fun u : (↥(Iic (0 : ℕ)) → α) ↦ u ⟨0, mem_Iic.2 le_rfl⟩) ∘
      (MeasurableEquiv.piUnique fun _ : ↥(Iic (0 : ℕ)) ↦ α).symm = id := by
    funext a; simp [MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim_const]
  calc (inhomogMarkovLaw ν κ).map (fun x ↦ x 0)
      = ((inhomogMarkovLaw ν κ).map (frestrictLe 0)).map
          (fun u : (↥(Iic (0 : ℕ)) → α) ↦ u ⟨0, mem_Iic.2 le_rfl⟩) :=
        (Measure.map_map (μ := inhomogMarkovLaw ν κ) (f := frestrictLe 0)
          (g := fun u : (↥(Iic (0 : ℕ)) → α) ↦ u ⟨0, mem_Iic.2 le_rfl⟩)
          (by fun_prop) (measurable_frestrictLe 0)).symm
    _ = ν := by
        rw [inhomogMarkovLaw_map_frestrictLe_zero,
          Measure.map_map (g := fun u : (↥(Iic (0 : ℕ)) → α) ↦ u ⟨0, mem_Iic.2 le_rfl⟩)
            (by fun_prop) (MeasurableEquiv.measurable _), hid, Measure.map_id]

/-- **Prefix–successor Markov recursion**: for an s-finite initial measure `ν`, the joint law of
the prefix `(x 0, …, x n)` and `x (n + 1)` under `inhomogMarkovLaw ν κ` is the prefix law
extended by one `κ n`-step out of the last prefix coordinate. -/
theorem inhomogMarkovLaw_map_prefix_succ_eq_compProd [SFinite ν] (n : ℕ) :
    (inhomogMarkovLaw ν κ).map (fun x ↦ ((fun i : Fin (n + 1) ↦ x i.val), x (n + 1))) =
      ((inhomogMarkovLaw ν κ).map fun x (i : Fin (n + 1)) ↦ x i.val) ⊗ₘ
        (κ n).comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n)) := by
  have he : Measurable (iicEquivFin (α := α) n) := (iicEquivFin (α := α) n).measurable
  have hstep : inhomogStepKernel κ n =
      ((κ n).comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n))
        (measurable_pi_apply (Fin.last n))).comap (iicEquivFin (α := α) n) he := by
    ext u s _; simp [inhomogStepKernel_apply, Kernel.comap_apply, iicEquivFin_apply]
  calc (inhomogMarkovLaw ν κ).map (fun x ↦ ((fun i : Fin (n + 1) ↦ x i.val), x (n + 1)))
      = ((inhomogMarkovLaw ν κ).map (fun x ↦ (frestrictLe n x, x (n + 1)))).map
          (Prod.map (iicEquivFin (α := α) n) id) := by
        rw [Measure.map_map (he.prodMap measurable_id) (by fun_prop)]
        congr 1; funext x; apply Prod.ext
        · funext i; simp [frestrictLe, iicEquivFin_apply]
        · rfl
    _ = (((inhomogMarkovLaw ν κ).map (frestrictLe n)) ⊗ₘ inhomogStepKernel κ n).map
          (Prod.map (iicEquivFin (α := α) n) id) := by
        rw [inhomogMarkovLaw_def,
          Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite]
    _ = ((inhomogMarkovLaw ν κ).map (frestrictLe n)).map (iicEquivFin (α := α) n) ⊗ₘ
          (κ n).comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n))
            (measurable_pi_apply (Fin.last n)) := by
        rw [hstep]; exact Measure.map_prodMap_compProd_comap _ _ he
    _ = _ := by
        rw [Measure.map_map he (measurable_frestrictLe n)]
        congr 2; funext x i; exact iicEquivFin_apply n (frestrictLe n x) i

/-- **Two-coordinate transition law**: for an s-finite initial measure `ν`, the joint law of
`(x n, x (n + 1))` under `inhomogMarkovLaw ν κ` is the time-`n` marginal composed with `κ n`. -/
theorem inhomogMarkovLaw_map_pair_succ [SFinite ν] (n : ℕ) :
    (inhomogMarkovLaw ν κ).map (fun x ↦ (x n, x (n + 1))) =
      ((inhomogMarkovLaw ν κ).map fun x ↦ x n) ⊗ₘ κ n := by
  have hlast : Measurable fun w : Fin (n + 1) → α ↦ w (Fin.last n) := measurable_pi_apply _
  calc (inhomogMarkovLaw ν κ).map (fun x ↦ (x n, x (n + 1)))
      = ((inhomogMarkovLaw ν κ).map fun x ↦ ((fun i : Fin (n + 1) ↦ x i.val), x (n + 1))).map
          (Prod.map (fun w : Fin (n + 1) → α ↦ w (Fin.last n)) id) := by
        rw [Measure.map_map (hlast.prodMap measurable_id) (by fun_prop)]; rfl
    _ = (((inhomogMarkovLaw ν κ).map fun x (i : Fin (n + 1)) ↦ x i.val) ⊗ₘ
          (κ n).comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n)) hlast).map
          (Prod.map (fun w : Fin (n + 1) → α ↦ w (Fin.last n)) id) := by
        rw [inhomogMarkovLaw_map_prefix_succ_eq_compProd]
    _ = ((inhomogMarkovLaw ν κ).map fun x (i : Fin (n + 1)) ↦ x i.val).map
          (fun w : Fin (n + 1) → α ↦ w (Fin.last n)) ⊗ₘ κ n :=
        Measure.map_prodMap_compProd_comap _ _ hlast
    _ = _ := by rw [Measure.map_map hlast (by fun_prop)]; rfl

/-- **One-step marginal evolution**: for an s-finite initial measure `ν`, the marginal at time
`n + 1` is the marginal at time `n` pushed forward by `κ n`. -/
theorem inhomogMarkovLaw_map_eval_succ [SFinite ν] (n : ℕ) :
    (inhomogMarkovLaw ν κ).map (fun x ↦ x (n + 1)) =
      κ n ∘ₘ ((inhomogMarkovLaw ν κ).map fun x ↦ x n) := by
  rw [← Measure.snd_compProd, ← inhomogMarkovLaw_map_pair_succ, Measure.snd_map_prodMk₀]
  exacts [(measurable_pi_apply n).aemeasurable, (measurable_pi_apply (n + 1)).aemeasurable]

private theorem comap_apply_prodMk_preimage_singleton {n : ℕ}
    (κ₀ : Kernel α α) (w : Fin (n + 2) → α) (v : Fin (n + 1) → α) :
    (κ₀.comap (fun y : Fin (n + 1) → α ↦ y (Fin.last n)) (measurable_pi_apply (Fin.last n))) v
        (Prod.mk v ⁻¹' ({(Fin.init w, w (Fin.last (n + 1)))} :
          Set ((Fin (n + 1) → α) × α))) =
      Set.indicator {Fin.init w}
        (fun _ ↦ κ₀ (w (Fin.last n).castSucc) {w (Fin.last (n + 1))}) v := by
  by_cases hv : v = Fin.init w
  · subst hv
    have hfibre : (Prod.mk (Fin.init w) ⁻¹'
        ({(Fin.init w, w (Fin.last (n + 1)))} : Set ((Fin (n + 1) → α) × α))) =
        {w (Fin.last (n + 1))} := by ext c; simp
    rw [hfibre, Kernel.comap_apply]; simp [Fin.init]
  · have hfibre : (Prod.mk v ⁻¹'
        ({(Fin.init w, w (Fin.last (n + 1)))} : Set ((Fin (n + 1) → α) × α))) = ∅ := by
      ext c; simp [hv]
    rw [hfibre]; simp [hv]

/-- **Finite-path singleton mass formula**: for an s-finite initial measure `ν` on a space with
measurable singletons, the probability of observing the finite prefix `w : Fin (n + 1) → α`
equals the initial weight of `w 0` times the product of the step transition weights
`κ i.1 (w i.castSucc) {w i.succ}`. -/
theorem inhomogMarkovLaw_map_prefix_apply_singleton [SFinite ν]
    [MeasurableSingletonClass α] (n : ℕ) (w : Fin (n + 1) → α) :
    ((inhomogMarkovLaw ν κ).map fun x (i : Fin (n + 1)) ↦ x i.val) {w} =
      ν {w 0} * ∏ i : Fin n, κ i.val (w i.castSucc) {w i.succ} := by
  induction n with
  | zero =>
    have hc : (fun (x : ℕ → α) (i : Fin 1) ↦ x i.val) =
        (fun (a : α) (_ : Fin 1) ↦ a) ∘ (fun x : ℕ → α ↦ x 0) := by funext x i; simp
    have hpre : (fun (a : α) (_ : Fin 1) ↦ a) ⁻¹' {w} = {w 0} := by
      ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
      exact ⟨fun h ↦ h 0, fun h i ↦ by rw [h, Subsingleton.elim (0 : Fin 1) i]⟩
    rw [hc, ← Measure.map_map (by fun_prop) (by fun_prop), inhomogMarkovLaw_map_eval_zero,
      Measure.map_apply (by fun_prop) (measurableSet_singleton w), hpre]
    simp
  | succ n ih =>
    have hpre : (fun (x : ℕ → α) (i : Fin (n + 2)) ↦ x i.val) ⁻¹' {w} =
        (fun x : ℕ → α ↦ ((fun i : Fin (n + 1) ↦ x i.val), x (n + 1))) ⁻¹'
          {(Fin.init w, w (Fin.last (n + 1)))} := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, funext_iff]
      exact ⟨fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last (n + 1))⟩,
        fun h i ↦ Fin.lastCases h.2 (fun j ↦ h.1 j) i⟩
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton w), hpre,
      ← Measure.map_apply (by fun_prop) (measurableSet_singleton _),
      inhomogMarkovLaw_map_prefix_succ_eq_compProd,
      Measure.compProd_apply (measurableSet_singleton _),
      lintegral_congr (comap_apply_prodMk_preimage_singleton (κ n) w),
      lintegral_indicator (measurableSet_singleton _), setLIntegral_const, ih (Fin.init w),
      Fin.prod_univ_castSucc]
    simp only [Fin.init, Fin.castSucc_zero, Fin.val_castSucc, Fin.val_last, Fin.succ_last,
      Fin.succ_castSucc]
    ring

/-- **Prefix-law singleton formula** for the coordinate process under `inhomogMarkovLaw ν κ`. -/
theorem inhomogMarkovLaw_prefixLaw_singleton [SFinite ν]
    [MeasurableSingletonClass α] (n : ℕ) (w : Fin (n + 1) → α) :
    prefixLaw (inhomogMarkovLaw ν κ) (fun i x ↦ x i) (n + 1) {w} =
      ν {w 0} * ∏ i : Fin n, κ i.val (w i.castSucc) {w i.succ} := by
  rw [prefixLaw_def, blockLaw_def]; exact inhomogMarkovLaw_map_prefix_apply_singleton ν κ n w

private theorem map_comp_eq_of_map_eq {β γ δ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] {μ μ' : Measure β} {g : γ → δ} {h : β → γ} (hg : Measurable g)
    (hh : Measurable h) (heq : μ.map h = μ'.map h) : μ.map (g ∘ h) = μ'.map (g ∘ h) := by
  rw [← Measure.map_map hg hh, ← Measure.map_map hg hh, heq]

/-- **Uniqueness of the inhomogeneous Markov path law**: for a finite initial measure `ν`, any
measure on `ℕ → α` with time-`0` marginal `ν` satisfying the prefix–successor composition-product
recursion equals `inhomogMarkovLaw ν κ`. -/
theorem Measure.eq_inhomogMarkovLaw [IsFiniteMeasure ν]
    {μ : Measure (ℕ → α)} (h₀ : μ.map (fun x ↦ x 0) = ν)
    (hstep : ∀ n, μ.map (fun x ↦ ((fun i : Fin (n + 1) ↦ x i.val), x (n + 1))) =
      (μ.map fun x (i : Fin (n + 1)) ↦ x i.val) ⊗ₘ
        (κ n).comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))) :
    μ = inhomogMarkovLaw ν κ := by
  have hpre : ∀ n : ℕ, μ.map (fun x (i : Fin (n + 1)) ↦ x i.val) =
      (inhomogMarkovLaw ν κ).map (fun x (i : Fin (n + 1)) ↦ x i.val) := by
    intro n; induction n with
    | zero =>
      have hc : (fun (x : ℕ → α) (i : Fin 1) ↦ x i.val) =
          (fun (a : α) (_ : Fin 1) ↦ a) ∘ (fun x : ℕ → α ↦ x 0) := by
        funext x i; simp [Fin.fin_one_eq_zero i]
      rw [hc]
      exact map_comp_eq_of_map_eq (by fun_prop) (by fun_prop)
        (h₀.trans (inhomogMarkovLaw_map_eval_zero ν κ).symm)
    | succ n ih =>
      have hc : (fun (x : ℕ → α) (i : Fin (n + 2)) ↦ x i.val) =
          (fun p : (Fin (n + 1) → α) × α ↦ Fin.snoc p.1 p.2) ∘
            (fun x : ℕ → α ↦ ((fun i : Fin (n + 1) ↦ x i.val), x (n + 1))) := by
        funext x i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      have hsnoc : Measurable
          fun p : (Fin (n + 1) → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (n + 2) → α) :=
        measurable_pi_iff.2 fun i ↦ Fin.lastCases (by simp only [Fin.snoc_last]; fun_prop)
          (fun j ↦ by simp only [Fin.snoc_castSucc]; fun_prop) i
      rw [hc]; refine map_comp_eq_of_map_eq hsnoc (by fun_prop) ?_
      rw [hstep, ih, inhomogMarkovLaw_map_prefix_succ_eq_compProd]
  refine (measure_eq_of_prefixProj_map_eq fun n ↦ ?_).symm
  have hc : prefixProj α n = (fun (w : Fin (n + 1) → α) (i : Fin n) ↦ w i.castSucc) ∘
      (fun x (i : Fin (n + 1)) ↦ x i.val) := by funext x i; simp
  rw [hc]; exact map_comp_eq_of_map_eq (by fun_prop) (by fun_prop) (hpre n).symm

/-- **Coincidence with homogeneous path law**: for a finite initial measure `ν` and a constant
kernel sequence `fun _ ↦ κ₀`, `inhomogMarkovLaw ν (fun _ ↦ κ₀)` coincides with
`TauCeti.Probability.markovChainLaw ν κ₀`. -/
theorem inhomogMarkovLaw_const [IsFiniteMeasure ν] (κ₀ : Kernel α α) [IsMarkovKernel κ₀] :
    inhomogMarkovLaw ν (fun _ ↦ κ₀) = markovChainLaw ν κ₀ :=
  Measure.eq_markovChainLaw ν κ₀ (inhomogMarkovLaw_map_eval_zero ν (fun _ ↦ κ₀))
    (inhomogMarkovLaw_map_prefix_succ_eq_compProd ν (fun _ ↦ κ₀))

end PathLaw

section ProcessAndMarkovProperty

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) (κ : ℕ → Kernel α α)
  [∀ n, IsMarkovKernel (κ n)]

/-- **Recursive characterization of a time-inhomogeneous Markov chain**: for a finite initial
measure `ν`, a coordinatewise a.e. measurable process `X` has path law `inhomogMarkovLaw ν κ`
if and only if `X 0` has law `ν` and each prefix–successor pair `((X 0, …, X n), X (n + 1))`
has law equal to `prefixLaw μ X (n + 1)` composed with `κ n` out of the last coordinate. -/
theorem hasLaw_inhomogMarkovLaw_iff [IsFiniteMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ n, AEMeasurable (X n) μ) :
    HasLaw (fun ω n ↦ X n ω) (inhomogMarkovLaw ν κ) μ ↔
      μ.map (X 0) = ν ∧ ∀ n, μ.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), X (n + 1) ω)) =
        prefixLaw μ X (n + 1) ⊗ₘ
          (κ n).comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n))
            (measurable_pi_apply (Fin.last n)) := by
  have hY : AEMeasurable (fun ω n ↦ X n ω) μ := AEMeasurable.of_eval hX
  have hpre := fun n ↦ (map_prefixProj_pathLaw μ hY n).symm
  have h₀ : μ.map (X 0) = (pathLaw μ X).map fun x ↦ x 0 := by
    rw [pathLaw_def, AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable hY]
    rfl
  have hstep : ∀ n, μ.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), X (n + 1) ω)) =
      (pathLaw μ X).map fun x ↦ ((fun i : Fin (n + 1) ↦ x i.val), x (n + 1)) := fun n ↦ by
    rw [pathLaw_def, AEMeasurable.map_map_of_aemeasurable
      (g := fun x : ℕ → α ↦ ((fun i : Fin (n + 1) ↦ x i.val), x (n + 1))) (by fun_prop) hY]
    rfl
  simp only [h₀, hstep, hpre]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hY, Measure.eq_inhomogMarkovLaw ν κ h.1 h.2⟩⟩
  rw [pathLaw_def, h.map_eq]
  exact ⟨inhomogMarkovLaw_map_eval_zero ν κ, inhomogMarkovLaw_map_prefix_succ_eq_compProd ν κ⟩

/-- **Product-formula characterization of a time-inhomogeneous Markov chain** on a countable state
space with measurable singletons: for a finite initial measure `ν`, a coordinatewise a.e. measurable
process `X` has path law `inhomogMarkovLaw ν κ` if and only if each finite prefix `w` has mass
`ν {w 0} * ∏ i, κ i (w i) {w (i + 1)}`. -/
theorem hasLaw_inhomogMarkovLaw_iff_prefixLaw_singleton [IsFiniteMeasure ν]
    [Countable α] [MeasurableSingletonClass α]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ n, AEMeasurable (X n) μ) :
    HasLaw (fun ω n ↦ X n ω) (inhomogMarkovLaw ν κ) μ ↔
      ∀ (n : ℕ) (w : Fin (n + 1) → α), prefixLaw μ X (n + 1) {w} =
        ν {w 0} * ∏ i : Fin n, κ i.val (w i.castSucc) {w i.succ} := by
  have hchain : ∀ n, prefixLaw (inhomogMarkovLaw ν κ) (fun i x ↦ x i) n =
      (inhomogMarkovLaw ν κ).map (prefixProj α n) := fun n ↦ by
    rw [← map_prefixProj_pathLaw (X := fun i (x : ℕ → α) ↦ x i) _ measurable_id.aemeasurable,
      pathLaw_coord]
  refine ⟨fun h n w ↦ ?_, fun h ↦ ⟨AEMeasurable.of_eval hX, ?_⟩⟩
  · rw [← map_prefixProj_pathLaw μ h.aemeasurable, pathLaw_def, h.map_eq, ← hchain]
    exact inhomogMarkovLaw_prefixLaw_singleton ν κ n w
  have hsucc : ∀ n,
      prefixLaw μ X (n + 1) = prefixLaw (inhomogMarkovLaw ν κ) (fun i x ↦ x i) (n + 1) :=
    fun n ↦ Measure.ext_of_singleton fun w ↦ by rw [h n w, inhomogMarkovLaw_prefixLaw_singleton]
  refine (measure_eq_of_prefixProj_map_eq fun n ↦ ?_).symm
  have hcoord : ∀ i : Fin (n + 1), AEMeasurable (fun x : ℕ → α ↦ x i.val) (inhomogMarkovLaw ν κ) :=
    fun i ↦ (measurable_pi_apply _).aemeasurable
  rw [← hchain, ← pathLaw_def, map_prefixProj_pathLaw μ (AEMeasurable.of_eval hX)]
  calc prefixLaw (inhomogMarkovLaw ν κ) (fun i x ↦ x i) n
      = (prefixLaw (inhomogMarkovLaw ν κ) (fun i x ↦ x i) (n + 1)).map
          fun x i ↦ x (Fin.castLE (Nat.le_succ n) i) :=
        (map_prefixLaw_castLE _ (Nat.le_succ n) hcoord).symm
    _ = (prefixLaw μ X (n + 1)).map fun x i ↦ x (Fin.castLE (Nat.le_succ n) i) := by rw [hsucc]
    _ = prefixLaw μ X n := map_prefixLaw_castLE μ (Nat.le_succ n) fun i ↦ hX i.val

/-- **One-step Markov property for past events on path space**: for an s-finite initial measure `ν`,
any `Filtration.piLE n`-measurable event `B`, and any measurable `C : Set α`,
`inhomogMarkovLaw ν κ (B ∩ {x | x (n + 1) ∈ C}) = ∫⁻ x in B, κ n (x n) C`. -/
theorem inhomogMarkovLaw_inter_preimage_eval_succ [SFinite ν] (n : ℕ)
    {B : Set (ℕ → α)} (hB : MeasurableSet[Filtration.piLE n] B)
    {C : Set α} (hC : MeasurableSet C) :
    inhomogMarkovLaw ν κ (B ∩ (fun x ↦ x (n + 1)) ⁻¹' C) =
      ∫⁻ x in B, κ n (x n) C ∂inhomogMarkovLaw ν κ := by
  rw [Filtration.piLE_eq_comap_prefix] at hB; obtain ⟨A, hA, rfl⟩ := hB
  have hpre : Measurable fun x : ℕ → α ↦ fun i : Fin (n + 1) ↦ x i.val := by fun_prop
  have hfib : (fun (x : ℕ → α) (i : Fin (n + 1)) ↦ x i.val) ⁻¹' A ∩
      (fun x : ℕ → α ↦ x (n + 1)) ⁻¹' C =
      (fun x : ℕ → α ↦ ((fun i : Fin (n + 1) ↦ x i.val), x (n + 1))) ⁻¹' (A ×ˢ C) := rfl
  rw [hfib, ← Measure.map_apply (hpre.prodMk (measurable_pi_apply _)) (hA.prod hC),
    inhomogMarkovLaw_map_prefix_succ_eq_compProd, Measure.compProd_apply_prod hA hC,
    setLIntegral_map hA (Kernel.measurable_coe _ hC) hpre]
  simp [Kernel.comap_apply]

/-- **One-step Markov property for events of a general process**: if the path of `X` has law
`inhomogMarkovLaw ν κ` (with `[SFinite ν]`) and each coordinate `X k` is measurable, then for any
event `B` measurable with respect to `(X 0, …, X n)` and measurable `C : Set α`,
`μ (B ∩ X (n + 1) ⁻¹' C) = ∫⁻ ω in B, κ n (X n ω) C ∂μ`. -/
theorem HasLaw.inhomogMarkov_inter_preimage_eval_succ
    {ν : Measure α} [SFinite ν] {κ : ℕ → Kernel α α} [∀ n, IsMarkovKernel (κ n)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → α}
    (h : HasLaw (fun ω n ↦ X n ω) (inhomogMarkovLaw ν κ) μ)
    (hX : ∀ n, Measurable (X n)) (n : ℕ) {B : Set Ω}
    (hB : MeasurableSet[MeasurableSpace.comap (fun ω (i : Fin (n + 1)) ↦ X i ω) inferInstance] B)
    {C : Set α} (hC : MeasurableSet C) :
    μ (B ∩ (X (n + 1)) ⁻¹' C) = ∫⁻ ω in B, κ n (X n ω) C ∂μ := by
  obtain ⟨A, hA, rfl⟩ := hB
  let φ : Ω → ℕ → α := fun ω k ↦ X k ω
  have hφ : Measurable φ := measurable_pi_iff.2 hX
  let B' : Set (ℕ → α) := (fun (x : ℕ → α) (i : Fin (n + 1)) ↦ x i.val) ⁻¹' A
  have hB' : MeasurableSet[Filtration.piLE n] B' := by
    rw [Filtration.piLE_eq_comap_prefix]; exact ⟨A, hA, rfl⟩
  have hB'_meas : MeasurableSet B' := Filtration.le _ n _ hB'
  have hκ_meas : Measurable fun x : ℕ → α ↦ κ n (x n) C :=
    ((κ n).measurable_coe hC).comp (measurable_pi_apply n)
  change μ (φ ⁻¹' (B' ∩ (fun x : ℕ → α ↦ x (n + 1)) ⁻¹' C)) =
    ∫⁻ ω in φ ⁻¹' B', κ n (φ ω n) C ∂μ
  rw [← Measure.map_apply hφ (hB'_meas.inter (hC.preimage (measurable_pi_apply (n + 1)))),
    h.map_eq, inhomogMarkovLaw_inter_preimage_eval_succ ν κ n hB' hC,
    ← h.map_eq, setLIntegral_map hB'_meas hκ_meas hφ]

private lemma hasLaw_compProd_succ_bridge
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {ν : Measure α} [IsFiniteMeasure ν] {κ : ℕ → Kernel α α} [∀ n, IsMarkovKernel (κ n)]
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (h : HasLaw (fun ω n ↦ X n ω) (inhomogMarkovLaw ν κ) μ)
    (hX : ∀ n, Measurable (X n)) (n : ℕ) {g : α → E} (hg : StronglyMeasurable g)
    (hgInt : Integrable (fun ω ↦ g (X (n + 1) ω)) μ) :
    μ.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), X (n + 1) ω)) =
      (μ.map fun ω (i : Fin (n + 1)) ↦ X i ω) ⊗ₘ
        ((κ n).comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))) ∧
    Integrable (fun p : (Fin (n + 1) → α) × α ↦ g p.2)
      ((μ.map fun ω (i : Fin (n + 1)) ↦ X i ω) ⊗ₘ
        ((κ n).comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n)))) := by
  have hfin : IsFiniteMeasure μ := h.isFiniteMeasure
  have hW : Measurable fun ω (i : Fin (n + 1)) ↦ X i ω := measurable_pi_iff.2 fun i ↦ hX i.val
  let η := (κ n).comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n))
    (measurable_pi_apply (Fin.last n))
  have hpair : μ.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), X (n + 1) ω)) =
      (μ.map fun ω (i : Fin (n + 1)) ↦ X i ω) ⊗ₘ η := by
    have hrec := (hasLaw_inhomogMarkovLaw_iff ν κ fun k ↦ (hX k).aemeasurable).1 h
    simpa [η, prefixLaw_def, blockLaw_def] using hrec.2 n
  have hsnd : μ.map (X (n + 1)) = η ∘ₘ (μ.map fun ω (i : Fin (n + 1)) ↦ X i ω) := by
    rw [← Measure.snd_compProd, ← hpair, Measure.snd_map_prodMk hW (hX (n + 1))]
  have hg_map : Integrable g (η ∘ₘ (μ.map fun ω (i : Fin (n + 1)) ↦ X i ω)) := by
    rw [← hsnd]
    exact (integrable_map_measure hg.aestronglyMeasurable (hX (n + 1)).aemeasurable).2 hgInt
  exact ⟨hpair, (Measure.integrable_compProd_snd_iff hg.aestronglyMeasurable).2 hg_map⟩

/-- **Integrability of one-step kernel expectations**: if `X` has path law `inhomogMarkovLaw ν κ`
with finite initial measure `ν` and `g : α → E` is strongly measurable with
`Integrable (fun ω ↦ g (X (n + 1) ω)) μ`, then `ω ↦ ∫ y, g y ∂κ n (X n ω)` is `μ`-integrable. -/
theorem HasLaw.integrable_integral_succ_inhomogMarkov
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure α} [IsFiniteMeasure ν] {κ : ℕ → Kernel α α} [∀ n, IsMarkovKernel (κ n)]
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (h : HasLaw (fun ω n ↦ X n ω) (inhomogMarkovLaw ν κ) μ)
    (hX : ∀ n, Measurable (X n)) (n : ℕ)
    {g : α → E} (hg : StronglyMeasurable g)
    (hgInt : Integrable (fun ω ↦ g (X (n + 1) ω)) μ) :
    Integrable (fun ω ↦ ∫ y, g y ∂κ n (X n ω)) μ := by
  have hfin : IsFiniteMeasure μ := h.isFiniteMeasure
  have hW : Measurable fun ω (i : Fin (n + 1)) ↦ X i ω := measurable_pi_iff.2 fun i ↦ hX i.val
  have hg_int_W := (hasLaw_compProd_succ_bridge h hX n hg hgInt).2.integral_compProd
  have h_comp := (integrable_map_measure hg_int_W.aestronglyMeasurable hW.aemeasurable).1 hg_int_W
  convert h_comp using 1
  funext ω; simp [Kernel.comap_apply]

/-- **One-step conditional expectation Markov property**: if `X` has path law
`inhomogMarkovLaw ν κ` with finite initial measure `ν`, each `X k` is measurable, and `g : α → E`
is strongly measurable with `Integrable (fun ω ↦ g (X (n + 1) ω)) μ`, then the conditional
expectation of `g (X (n + 1))` given the history `(X 0, …, X n)` equals
`ω ↦ ∫ y, g y ∂κ n (X n ω)` almost surely. -/
theorem HasLaw.condExp_comp_succ_inhomogMarkov
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ν : Measure α} [IsFiniteMeasure ν] {κ : ℕ → Kernel α α} [∀ n, IsMarkovKernel (κ n)]
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (h : HasLaw (fun ω n ↦ X n ω) (inhomogMarkovLaw ν κ) μ)
    (hX : ∀ n, Measurable (X n)) (n : ℕ)
    {g : α → E} (hg : StronglyMeasurable g)
    (hgInt : Integrable (fun ω ↦ g (X (n + 1) ω)) μ) :
    μ[fun ω ↦ g (X (n + 1) ω) |
      MeasurableSpace.comap (fun ω (i : Fin (n + 1)) ↦ X i ω) inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ y, g y ∂κ n (X n ω) := by
  have hfin : IsFiniteMeasure μ := h.isFiniteMeasure
  let W : Ω → Fin (n + 1) → α := fun ω i ↦ X i ω
  have hW : Measurable W := measurable_pi_iff.2 fun i ↦ hX i.val
  let η := (κ n).comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n)) (measurable_pi_apply _)
  obtain ⟨hpair, hg_cp⟩ := hasLaw_compProd_succ_bridge h hX n hg hgInt
  have hg_rhs := PaperLib.ProbabilityTheory.HasLaw.integrable_integral_succ_inhomogMarkov
    h hX n hg hgInt
  have h_sm_rhs : AEStronglyMeasurable[MeasurableSpace.comap W inferInstance]
      (fun ω ↦ ∫ y, g y ∂κ n (X n ω)) μ := by
    have h_comp : (fun ω ↦ ∫ y, g y ∂κ n (X n ω)) = (fun w ↦ ∫ y, g y ∂η w) ∘ W := by
      funext ω; simp [W, η, Kernel.comap_apply, Fin.val_last]
    rw [h_comp]
    exact (hg.integral_kernel.comp_measurable (comap_measurable W)).aestronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq hW.comap_le hgInt
    (fun s _ _ ↦ hg_rhs.integrableOn) ?_ h_sm_rhs).symm
  rintro - ⟨A, hA, rfl⟩ -
  have hfib : (fun ω ↦ (W ω, X (n + 1) ω)) ⁻¹' (A ×ˢ Set.univ) = W ⁻¹' A := by ext ω; simp
  have hg_prod_sm : AEStronglyMeasurable (fun p : (Fin (n + 1) → α) × α ↦ g p.2)
      (μ.map fun ω ↦ (W ω, X (n + 1) ω)) := by rw [hpair]; exact hg_cp.aestronglyMeasurable
  calc ∫ ω in W ⁻¹' A, ∫ y, g y ∂κ n (X n ω) ∂μ
      = ∫ ω in W ⁻¹' A, (fun w ↦ ∫ y, g y ∂η w) (W ω) ∂μ :=
        setIntegral_congr_fun (hA.preimage hW) fun ω _ ↦ by
          simp [W, η, Kernel.comap_apply, Fin.val_last]
    _ = ∫ w in A, ∫ y, g y ∂η w ∂(μ.map W) :=
        (setIntegral_map hA hg.integral_kernel.aestronglyMeasurable hW.aemeasurable).symm
    _ = ∫ p in A ×ˢ Set.univ, g p.2 ∂((μ.map W) ⊗ₘ η) := by
        have hcp := Measure.setIntegral_compProd (κ := η) hA MeasurableSet.univ hg_cp.integrableOn
        simpa [Measure.restrict_univ] using hcp.symm
    _ = ∫ p in A ×ˢ Set.univ, g p.2 ∂(μ.map fun ω ↦ (W ω, X (n + 1) ω)) := by rw [hpair]
    _ = ∫ ω in (fun ω ↦ (W ω, X (n + 1) ω)) ⁻¹' (A ×ˢ Set.univ), g (X (n + 1) ω) ∂μ :=
        setIntegral_map (hA.prod MeasurableSet.univ) hg_prod_sm
          (hW.prodMk (hX (n + 1))).aemeasurable
    _ = ∫ ω in W ⁻¹' A, g (X (n + 1) ω) ∂μ := by rw [hfib]

/-- **Bounded real-valued conditional expectation Markov property**: specialization of
`HasLaw.condExp_comp_succ_inhomogMarkov` to bounded measurable functions `g : α → ℝ`. -/
theorem HasLaw.condExp_comp_succ_inhomogMarkov_of_bounded
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure α} [IsFiniteMeasure ν]
    {κ : ℕ → Kernel α α} [∀ n, IsMarkovKernel (κ n)] {μ : Measure Ω} {X : ℕ → Ω → α}
    (h : HasLaw (fun ω n ↦ X n ω) (inhomogMarkovLaw ν κ) μ)
    (hX : ∀ n, Measurable (X n)) (n : ℕ) {g : α → ℝ} (hg : Measurable g)
    {C : ℝ} (hbd : ∀ a, |g a| ≤ C) :
    μ[fun ω ↦ g (X (n + 1) ω) |
      MeasurableSpace.comap (fun ω (i : Fin (n + 1)) ↦ X i ω) inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ y, g y ∂κ n (X n ω) := by
  have hfin : IsFiniteMeasure μ := h.isFiniteMeasure
  exact PaperLib.ProbabilityTheory.HasLaw.condExp_comp_succ_inhomogMarkov
    h hX n hg.stronglyMeasurable
    (Integrable.of_bound (hg.comp (hX (n + 1))).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ hbd (X (n + 1) ω)))

/-- **One-step conditional probability Markov property**: specialization of
`HasLaw.condExp_comp_succ_inhomogMarkov` to indicator functions of measurable sets `C : Set α`.
-/
theorem HasLaw.condExp_indicator_succ_inhomogMarkov
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure α} [IsFiniteMeasure ν]
    {κ : ℕ → Kernel α α} [∀ n, IsMarkovKernel (κ n)] {μ : Measure Ω} {X : ℕ → Ω → α}
    (h : HasLaw (fun ω n ↦ X n ω) (inhomogMarkovLaw ν κ) μ)
    (hX : ∀ n, Measurable (X n)) (n : ℕ) {C : Set α} (hC : MeasurableSet C) :
    μ[(X (n + 1) ⁻¹' C).indicator 1 |
      MeasurableSpace.comap (fun ω (i : Fin (n + 1)) ↦ X i ω) inferInstance] =ᵐ[μ]
      fun ω ↦ (κ n (X n ω)).real C := by
  have hfin : IsFiniteMeasure μ := h.isFiniteMeasure
  have hind : (X (n + 1) ⁻¹' C).indicator (1 : Ω → ℝ) =
      fun ω ↦ C.indicator (1 : α → ℝ) (X (n + 1) ω) := rfl
  have hg_sm : StronglyMeasurable (C.indicator (1 : α → ℝ)) :=
    (stronglyMeasurable_const : StronglyMeasurable fun _ : α ↦ (1 : ℝ)).indicator hC
  have hg_int : Integrable (fun ω ↦ C.indicator (1 : α → ℝ) (X (n + 1) ω)) μ := by
    rw [← hind]; exact (integrable_const (1 : ℝ)).indicator (hC.preimage (hX (n + 1)))
  have hce := PaperLib.ProbabilityTheory.HasLaw.condExp_comp_succ_inhomogMarkov
    h hX n hg_sm hg_int
  simp_rw [integral_indicator_one hC] at hce
  rwa [hind]

end ProcessAndMarkovProperty

section RandomizedSimulation

variable {α ξ Ω : Type*}

/-- **Time-inhomogeneous randomized trajectory**: starts at `g (u 0)` and evolves at step `n`
via `f n (x n) (u (n + 1))`. -/
def inhomogRandomizedChain (g : ξ → α) (f : ℕ → α → ξ → α) (u : ℕ → ξ) : ℕ → α
  | 0 => g (u 0)
  | n + 1 => f n (inhomogRandomizedChain g f u n) (u (n + 1))

/-- Value of `inhomogRandomizedChain` at time `0`. -/
@[simp]
theorem inhomogRandomizedChain_zero (g : ξ → α) (f : ℕ → α → ξ → α) (u : ℕ → ξ) :
    inhomogRandomizedChain g f u 0 = g (u 0) := by
  rfl

/-- One-step recurrence of `inhomogRandomizedChain` at time `n + 1`. -/
@[simp]
theorem inhomogRandomizedChain_succ (g : ξ → α) (f : ℕ → α → ξ → α) (u : ℕ → ξ) (n : ℕ) :
    inhomogRandomizedChain g f u (n + 1) = f n (inhomogRandomizedChain g f u n) (u (n + 1)) := by
  rfl

/-- **Causal dependence on noise coordinates**: `inhomogRandomizedChain g f u n` depends only on
the noise coordinates `u 0, …, u n`. -/
theorem inhomogRandomizedChain_congr (g : ξ → α) (f : ℕ → α → ξ → α) {u v : ℕ → ξ} {n : ℕ}
    (h : ∀ i ≤ n, u i = v i) :
    inhomogRandomizedChain g f u n = inhomogRandomizedChain g f v n := by
  induction n with
  | zero => simp [h 0 le_rfl]
  | succ n ih =>
    simp only [inhomogRandomizedChain_succ, h (n + 1) le_rfl,
      ih (fun i hi ↦ h i (hi.trans (Nat.le_succ n)))]

variable [MeasurableSpace α] [MeasurableSpace ξ] [MeasurableSpace Ω]

/-- Measurability of `inhomogRandomizedChain g f` from measurable `g` and jointly measurable
updates `f n`. -/
@[fun_prop]
theorem measurable_inhomogRandomizedChain {g : ξ → α} {f : ℕ → α → ξ → α}
    (hg : Measurable g) (hf : ∀ n, Measurable (Function.uncurry (f n))) :
    Measurable (inhomogRandomizedChain g f) := by
  apply measurable_pi_iff.mpr; intro n
  induction n with
  | zero => exact hg.comp (measurable_pi_apply 0)
  | succ n ih => exact (hf n).comp (ih.prodMk (measurable_pi_apply (n + 1)))

private theorem indepFun_inhomogRandomizedChain_prefix {g : ξ → α} {f : ℕ → α → ξ → α}
    (hg : Measurable g) (hf : ∀ n, Measurable (Function.uncurry (f n)))
    {U : ℕ → Ω → ξ} {P : Measure Ω} (hU : ∀ i, Measurable (U i))
    (hindep : iIndepFun U P) (n : ℕ) :
    IndepFun (fun ω (i : Fin (n + 1)) ↦ inhomogRandomizedChain g f (fun j ↦ U j ω) i)
      (U (n + 1)) P := by
  let extend (v : Set.Iic n → ξ) (j : ℕ) : ξ :=
    if h : j ≤ n then v ⟨j, h⟩ else v ⟨0, Nat.zero_le n⟩
  have hext : Measurable extend := by
    apply measurable_pi_iff.mpr; intro j
    by_cases h : j ≤ n <;> simp only [extend, h, ↓reduceDIte] <;> fun_prop
  let F (v : Set.Iic n → ξ) (i : Fin (n + 1)) := inhomogRandomizedChain g f (extend v) i
  have hF : Measurable F :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply (i : ℕ)).comp (measurable_inhomogRandomizedChain hg hf)).comp hext
  have h := hindep.indepFun_set (Set.Iic n) {n + 1}
    (by simp only [Set.disjoint_left, Set.mem_Iic, Set.mem_singleton_iff]; omega) hU
  have h' := h.comp hF (measurable_pi_apply ⟨n + 1, rfl⟩)
  convert h' using 1
  · funext ω i
    exact inhomogRandomizedChain_congr g f fun j hj ↦ by
      simp [extend, hj.trans (Nat.le_of_lt_succ i.isLt)]
  · rfl

/-- **Randomized simulation with time-varying noise laws**: independent noises `U i` with laws
`ρ i`, passed through `g` and `f n` with `(ρ (n + 1)).map (f n x) = κ n x`, realize
`inhomogMarkovLaw ν κ`. -/
theorem hasLaw_inhomogRandomizedChain_of_law {g : ξ → α} {f : ℕ → α → ξ → α}
    (hg : Measurable g) (hf : ∀ n, Measurable (Function.uncurry (f n)))
    {U : ℕ → Ω → ξ} {P : Measure Ω} (hU : ∀ i, Measurable (U i))
    (hindep : iIndepFun U P) {ρ : ℕ → Measure ξ} (hlaw : ∀ i, HasLaw (U i) (ρ i) P)
    (ν : Measure α) (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)]
    (hg_map : (ρ 0).map g = ν) (hf_map : ∀ n x, (ρ (n + 1)).map (f n x) = κ n x) :
    HasLaw (fun ω ↦ inhomogRandomizedChain g f (fun i ↦ U i ω)) (inhomogMarkovLaw ν κ) P := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure (ρ 0) := (hlaw 0).isProbabilityMeasure_iff.mp inferInstance
  have : IsProbabilityMeasure ν := hg_map ▸ inferInstanceAs (IsProbabilityMeasure ((ρ 0).map g))
  let X (ω : Ω) := inhomogRandomizedChain g f (fun i ↦ U i ω)
  have hX : Measurable X := (measurable_inhomogRandomizedChain hg hf).comp (by fun_prop)
  refine ⟨hX.aemeasurable, Measure.eq_inhomogMarkovLaw ν κ ?_ ?_⟩
  · rw [Measure.map_map (by fun_prop) hX, ← hg_map, ← (hlaw 0).map_eq, Measure.map_map hg (hU 0)]
    rfl
  · intro n
    let W (ω : Ω) (i : Fin (n + 1)) := X ω i
    have hW : Measurable W := by fun_prop
    let η := (κ n).comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n)) (measurable_pi_apply _)
    let F (w : Fin (n + 1) → α) (u : ξ) := f n (w (Fin.last n)) u
    have hF_meas : Measurable (Function.uncurry F) := by
      change Measurable
        (Function.uncurry (f n) ∘ fun p : (Fin (n + 1) → α) × ξ ↦ (p.1 (Fin.last n), p.2))
      exact (hf n).comp (((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk
        measurable_snd)
    calc (P.map X).map (fun x ↦ ((fun i : Fin (n + 1) ↦ x i.val), x (n + 1)))
        = P.map (fun ω ↦ (W ω, F (W ω) (U (n + 1) ω))) := by
          rw [Measure.map_map (by fun_prop) hX]; rfl
      _ = (P.map W) ⊗ₘ η :=
          (indepFun_inhomogRandomizedChain_prefix hg hf hU hindep n).map_prodMk_eq_compProd_of_map
            hW.aemeasurable (hlaw (n + 1)) η F hF_meas (fun w ↦ hf_map n (w (Fin.last n)))
      _ = _ := by rw [Measure.map_map (by fun_prop) hX]; rfl

/-- **Randomized simulation with identically distributed independent noise**: independent noises
`U i` with common law `ρ`, passed through `g` and `f : ℕ → α → ξ → α`, realize
`inhomogMarkovLaw ν κ`. -/
theorem hasLaw_inhomogRandomizedChain {g : ξ → α} {f : ℕ → α → ξ → α}
    (hg : Measurable g) (hf : ∀ n, Measurable (Function.uncurry (f n)))
    {U : ℕ → Ω → ξ} {P : Measure Ω} (hU : ∀ i, Measurable (U i))
    (hindep : iIndepFun U P) {ρ : Measure ξ} (hlaw : ∀ i, HasLaw (U i) ρ P)
    (ν : Measure α) (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)]
    (hg_map : ρ.map g = ν) (hf_map : ∀ n x, ρ.map (f n x) = κ n x) :
    HasLaw (fun ω ↦ inhomogRandomizedChain g f (fun i ↦ U i ω)) (inhomogMarkovLaw ν κ) P :=
  hasLaw_inhomogRandomizedChain_of_law hg hf hU hindep hlaw ν κ hg_map hf_map

/-- **Uniform noise realization on standard Borel spaces**: every initial probability measure `ν`
and Markov kernels `κ : ℕ → Kernel α α` on a nonempty standard Borel space admit measurable
uniform samplers generating `inhomogMarkovLaw ν κ` from i.i.d. uniform `[0, 1]` noise. -/
theorem exists_uniform_inhomogRandomizedChain [StandardBorelSpace α] [Nonempty α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)] :
    ∃ (g : unitInterval → α) (f : ℕ → α → unitInterval → α),
      Measurable g ∧ (∀ n, Measurable (Function.uncurry (f n))) ∧
      (volume : Measure unitInterval).map g = ν ∧
      (∀ n x, (volume : Measure unitInterval).map (f n x) = κ n x) ∧
      HasLaw (inhomogRandomizedChain g f) (inhomogMarkovLaw ν κ)
        (Measure.infinitePi (ι := ℕ) fun _ ↦ (volume : Measure unitInterval)) := by
  classical
  obtain ⟨g, hg, hg_map⟩ := ν.exists_measurable_map_eq
  have hstep : ∀ n, ∃ fₙ : α → unitInterval → α,
      Measurable (Function.uncurry fₙ) ∧
      ∀ x, (volume : Measure unitInterval).map (fₙ x) = κ n x :=
    fun n ↦ (κ n).exists_measurable_map_eq_unitInterval
  let f : ℕ → α → unitInterval → α := fun n ↦ (hstep n).choose
  exact ⟨g, f, hg, fun n ↦ (hstep n).choose_spec.1, hg_map, fun n ↦ (hstep n).choose_spec.2,
    hasLaw_inhomogRandomizedChain hg (fun n ↦ (hstep n).choose_spec.1)
      (fun i ↦ measurable_pi_apply i)
      (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id)
      (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
        Measure.infinitePi_map_eval (ι := ℕ) (fun _ ↦ (volume : Measure unitInterval)) i⟩)
      ν κ hg_map (fun n ↦ (hstep n).choose_spec.2)⟩

end RandomizedSimulation

section FactorProjection

/-- **Measurable factor of a time-inhomogeneous Markov chain**: if `f : S → γ` is measurable and
each transition kernel `η n` intertwines with `κ n` via `(η n s).map f = κ n (f s)`, then the
image process `n ↦ f (ω n)` under `inhomogMarkovLaw ν η` has law `inhomogMarkovLaw (ν.map f) κ`.
-/
theorem inhomogMarkovLaw_map_comp {S γ : Type*} [MeasurableSpace S] [MeasurableSpace γ]
    (ν : Measure S) [IsFiniteMeasure ν] (η : ℕ → Kernel S S) [∀ n, IsMarkovKernel (η n)]
    (κ : ℕ → Kernel γ γ) [∀ n, IsMarkovKernel (κ n)] {f : S → γ} (hf : Measurable f)
    (h : ∀ n s, (η n s).map f = κ n (f s)) :
    (inhomogMarkovLaw ν η).map (fun ω n ↦ f (ω n)) = inhomogMarkovLaw (ν.map f) κ := by
  have hX : ∀ n, Measurable fun ω : ℕ → S ↦ f (ω n) := fun n ↦ hf.comp (measurable_pi_apply n)
  refine ((hasLaw_inhomogMarkovLaw_iff (ν.map f) κ (X := fun n (ω : ℕ → S) ↦ f (ω n))
    fun n ↦ (hX n).aemeasurable).2 ⟨?_, fun n ↦ ?_⟩).map_eq
  · nth_rw 2 [← inhomogMarkovLaw_map_eval_zero ν η]
    rw [Measure.map_map hf (measurable_pi_apply 0)]; rfl
  refine Measure.ext_prod fun {A C} hA hC ↦ ?_
  have hpre : Measurable fun (ω : ℕ → S) (i : Fin (n + 1)) ↦ f (ω i.val) :=
    measurable_pi_iff.2 fun i ↦ hX i
  have hB : MeasurableSet[Filtration.piLE n]
      ((fun (ω : ℕ → S) (i : Fin (n + 1)) ↦ f (ω i.val)) ⁻¹' A) := by
    rw [Filtration.piLE_eq_comap_prefix]
    exact ⟨(fun (w : Fin (n + 1) → S) i ↦ f (w i)) ⁻¹' A,
      hA.preimage (measurable_pi_iff.2 fun i ↦ hf.comp (measurable_pi_apply i)), rfl⟩
  rw [prefixLaw_compProd_apply_prod (κ n) hX n hA hC,
    Measure.map_apply (hpre.prodMk (hX _)) (hA.prod hC)]
  change (inhomogMarkovLaw ν η)
      ((fun (ω : ℕ → S) (i : Fin (n + 1)) ↦ f (ω i.val)) ⁻¹' A ∩
        (fun ω : ℕ → S ↦ ω (n + 1)) ⁻¹' (f ⁻¹' C)) = _
  rw [inhomogMarkovLaw_inter_preimage_eval_succ ν η n hB (hf hC)]
  refine lintegral_congr fun ω ↦ ?_; rw [← Measure.map_apply hf hC, h n (ω n)]

/-- **Second-coordinate projection of a joint time-inhomogeneous chain**: if each step of a joint
chain on `β × α` has second marginal depending only on the second coordinate `a` via `κ n a`, then
the second-coordinate trajectory has law `inhomogMarkovLaw (νJoint.map Prod.snd) κ`. -/
theorem inhomogMarkovLaw_map_snd_eq {β α : Type*} [MeasurableSpace β] [MeasurableSpace α]
    (νJoint : Measure (β × α)) [IsFiniteMeasure νJoint]
    (κJoint : ℕ → Kernel (β × α) (β × α)) [∀ n, IsMarkovKernel (κJoint n)]
    (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)]
    (hsnd : ∀ n b a, (κJoint n (b, a)).map Prod.snd = κ n a) :
    (inhomogMarkovLaw νJoint κJoint).map (fun z n ↦ (z n).2) =
      inhomogMarkovLaw (νJoint.map Prod.snd) κ :=
  inhomogMarkovLaw_map_comp νJoint κJoint κ measurable_snd fun n p ↦ hsnd n p.1 p.2

/-- **Process-level second-coordinate factor theorem**: if `Z : ℕ → Ω → β × α` has path law
`inhomogMarkovLaw νJoint κJoint` and the second marginal of `κJoint n (b, a)` equals `κ n a`,
then `n ↦ (Z n).2` has path law `inhomogMarkovLaw (νJoint.map Prod.snd) κ`. -/
theorem HasLaw.snd_inhomogMarkovLaw {Ω β α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace α] {μ : Measure Ω}
    {νJoint : Measure (β × α)} [IsFiniteMeasure νJoint]
    {κJoint : ℕ → Kernel (β × α) (β × α)} [∀ n, IsMarkovKernel (κJoint n)]
    {κ : ℕ → Kernel α α} [∀ n, IsMarkovKernel (κ n)] {Z : ℕ → Ω → β × α}
    (hZ : HasLaw (fun ω n ↦ Z n ω) (inhomogMarkovLaw νJoint κJoint) μ)
    (hsnd : ∀ n b a, (κJoint n (b, a)).map Prod.snd = κ n a) :
    HasLaw (fun ω n ↦ (Z n ω).2) (inhomogMarkovLaw (νJoint.map Prod.snd) κ) μ := by
  rw [← inhomogMarkovLaw_map_snd_eq νJoint κJoint κ hsnd]
  exact (hasLaw_map (Measurable.of_eval fun n ↦
    measurable_snd.comp (measurable_pi_apply n)).aemeasurable).comp hZ

end FactorProjection

section Witnesses

/-- Concrete time-inhomogeneous kernel on `Bool`: `1 / 2` stay/flip at `n = 0`, and `1 / 4` stay,
`3 / 4` flip at `n ≥ 1`. -/
def inhomogBoolKernel (n : ℕ) : Kernel Bool Bool where
  toFun b := if n = 0 then (1 / 2 : ℝ≥0∞) • Measure.dirac b + (1 / 2 : ℝ≥0∞) • Measure.dirac (!b)
    else (1 / 4 : ℝ≥0∞) • Measure.dirac b + (3 / 4 : ℝ≥0∞) • Measure.dirac (!b)
  measurable' := Measurable.of_discrete

/-- Every `inhomogBoolKernel n` is a Markov kernel on `Bool`. -/
instance instIsMarkovKernelInhomogBoolKernel (n : ℕ) :
    IsMarkovKernel (inhomogBoolKernel n) := by
  refine ⟨fun b ↦ ⟨?_⟩⟩
  by_cases hn : n = 0
  · simp [inhomogBoolKernel, hn, ENNReal.inv_two_add_inv_two]
  · simp only [inhomogBoolKernel, hn, ↓reduceIte, Kernel.coe_mk, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 3 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]

/-- **Non-constancy and 2-step prefix witness on `Bool`**: `inhomogBoolKernel 0 ≠
inhomogBoolKernel 1`, and started from `Measure.dirac false`, `(false, true, false)` has exact mass
`3 / 8` (distinct from `1 / 4` under `inhomogBoolKernel 0`). -/
theorem inhomogBoolKernel_witness_nonconst_and_twoStep :
    Nontrivial Bool ∧ inhomogBoolKernel 0 ≠ inhomogBoolKernel 1 ∧
      ((inhomogMarkovLaw (Measure.dirac false) inhomogBoolKernel).map
        fun x (i : Fin 3) ↦ x i.val) {![false, true, false]} = 3 / 8 ∧
      ((inhomogMarkovLaw (Measure.dirac false) (fun _ ↦ inhomogBoolKernel 0)).map
        fun x (i : Fin 3) ↦ x i.val) {![false, true, false]} = 1 / 4 := by
  have hk0 : inhomogBoolKernel 0 false {true} = 1 / 2 := by simp [inhomogBoolKernel]
  have hk0' : inhomogBoolKernel 0 true {false} = 1 / 2 := by simp [inhomogBoolKernel]
  have hk1 : inhomogBoolKernel 1 true {false} = 3 / 4 := by simp [inhomogBoolKernel]
  have hk1' : inhomogBoolKernel 1 false {true} = 3 / 4 := by simp [inhomogBoolKernel]
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro heq
    have h01 := congrArg (fun k : Kernel Bool Bool ↦ k false {true}) heq
    rw [hk0, hk1'] at h01
    have h01r := congrArg ENNReal.toReal h01; norm_num at h01r
  · rw [inhomogMarkovLaw_map_prefix_apply_singleton, Fin.prod_univ_two]
    change (Measure.dirac false) {false} *
        (inhomogBoolKernel 0 false {true} * inhomogBoolKernel 1 true {false}) = 3 / 8
    rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl,
      Pi.one_apply, one_mul, hk0, hk1]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  · rw [inhomogMarkovLaw_map_prefix_apply_singleton, Fin.prod_univ_two]
    change (Measure.dirac false) {false} *
        (inhomogBoolKernel 0 false {true} * inhomogBoolKernel 0 true {false}) = 1 / 4
    rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl,
      Pi.one_apply, one_mul, hk0, hk0']
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num

/-- Initial distribution on `Bool × Bool` with mass `1 / 2` on `(false, false)` and
`(false, true)`. -/
def inhomogHiddenInitMeasure : Measure (Bool × Bool) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (false, false) + (1 / 2 : ℝ≥0∞) • Measure.dirac (false, true)

/-- `inhomogHiddenInitMeasure` is a probability measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureInhomogHiddenInit :
    IsProbabilityMeasure inhomogHiddenInitMeasure := by
  refine ⟨?_⟩; simp [inhomogHiddenInitMeasure, ENNReal.inv_two_add_inv_two]

/-- Joint transition kernels on `Bool × Bool`: at `n = 0`, `(b, a) ↦ (a, false)` stores the initial
second coordinate into the first coordinate; at `n ≥ 1`, `(b, a) ↦ (b, b)` copies the stored bit
back to the second coordinate. -/
def inhomogHiddenStepKernel (n : ℕ) : Kernel (Bool × Bool) (Bool × Bool) :=
  Kernel.deterministic (fun p : Bool × Bool ↦ if n = 0 then (p.2, false) else (p.1, p.1))
    Measurable.of_discrete

/-- Every `inhomogHiddenStepKernel n` is a Markov kernel on `Bool × Bool`. -/
instance instIsMarkovKernelInhomogHiddenStepKernel (n : ℕ) :
    IsMarkovKernel (inhomogHiddenStepKernel n) :=
  inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _))

/-- **Sharpness counterexample on `Bool × Bool`**: the second-coordinate transition law of
`inhomogHiddenStepKernel 1 (b, a)` depends on `b`, and the second-coordinate projection
`(z n).2` of `inhomogMarkovLaw inhomogHiddenInitMeasure inhomogHiddenStepKernel` is not equal to
`inhomogMarkovLaw (inhomogHiddenInitMeasure.map Prod.snd) κ` for any Markov kernels
`κ : ℕ → Kernel Bool Bool`. -/
theorem inhomogHiddenChain_snd_not_inhomogMarkovLaw :
    Nontrivial (Bool × Bool) ∧
      (inhomogHiddenStepKernel 1 (false, false)).map Prod.snd ≠
        (inhomogHiddenStepKernel 1 (true, false)).map Prod.snd ∧
      ∀ (κ : ℕ → Kernel Bool Bool) [∀ n, IsMarkovKernel (κ n)],
        (inhomogMarkovLaw inhomogHiddenInitMeasure inhomogHiddenStepKernel).map
            (fun z n ↦ (z n).2) ≠
          inhomogMarkovLaw (inhomogHiddenInitMeasure.map Prod.snd) κ := by
  refine ⟨inferInstance, ?_, fun κ _ heq ↦ ?_⟩
  · intro h; have h0 := congrArg (fun m : Measure Bool ↦ m {false}) h
    simp [inhomogHiddenStepKernel, Kernel.deterministic_apply] at h0
  · set P := inhomogMarkovLaw inhomogHiddenInitMeasure inhomogHiddenStepKernel
    let πsnd : (Fin 3 → Bool × Bool) → Fin 3 → Bool := fun u i ↦ (u i).2
    have hπsnd : Measurable πsnd :=
      measurable_pi_iff.2 fun i ↦ measurable_snd.comp (measurable_pi_apply i)
    have hsnd_path : Measurable (fun z : ℕ → Bool × Bool ↦ fun n ↦ (z n).2) :=
      measurable_pi_iff.2 fun n ↦ measurable_snd.comp (measurable_pi_apply n)
    have hpre_eq : ∀ w : Fin 3 → Bool,
        (P.map (fun z n ↦ (z n).2)).map (fun y (i : Fin 3) ↦ y i.val) {w} =
          (P.map (fun z (i : Fin 3) ↦ z i.val)) (πsnd ⁻¹' {w}) := fun w ↦ by
      have hcomp : (fun (y : ℕ → Bool) (i : Fin 3) ↦ y i.val) ∘
          (fun (z : ℕ → Bool × Bool) n ↦ (z n).2) =
          πsnd ∘ (fun (z : ℕ → Bool × Bool) (i : Fin 3) ↦ z i.val) := rfl
      rw [Measure.map_map (by fun_prop) hsnd_path, hcomp,
        ← Measure.map_map hπsnd (by fun_prop), Measure.map_apply hπsnd (measurableSet_singleton w)]
    let w₀ : Fin 3 → Bool := fun _ ↦ false
    let w₁ : Fin 3 → Bool := fun i ↦ decide (i = 2)
    let w₂ : Fin 3 → Bool := fun i ↦ decide (i ≠ 1)
    let u₀ : Fin 3 → Bool × Bool := fun _ ↦ (false, false)
    let u₂ : Fin 3 → Bool × Bool := fun i ↦
      if i = 0 then (false, true) else if i = 1 then (true, false) else (true, true)
    have hm0 : 1 / 2 ≤ ((inhomogMarkovLaw (inhomogHiddenInitMeasure.map Prod.snd) κ).map
        fun y (i : Fin 3) ↦ y i.val) {w₀} := by
      rw [← heq, hpre_eq w₀]
      refine le_trans (le_of_eq ?_) (measure_mono (Set.singleton_subset_iff.2
        (by ext i; fin_cases i <;> rfl : πsnd u₀ = w₀)))
      rw [inhomogMarkovLaw_map_prefix_apply_singleton, Fin.prod_univ_two]
      simp [inhomogHiddenInitMeasure, inhomogHiddenStepKernel, Kernel.deterministic_apply, u₀]
    have hm2 : 1 / 2 ≤ ((inhomogMarkovLaw (inhomogHiddenInitMeasure.map Prod.snd) κ).map
        fun y (i : Fin 3) ↦ y i.val) {w₂} := by
      rw [← heq, hpre_eq w₂]
      refine le_trans (le_of_eq ?_) (measure_mono (Set.singleton_subset_iff.2
        (by ext i; fin_cases i <;> rfl : πsnd u₂ = w₂)))
      rw [inhomogMarkovLaw_map_prefix_apply_singleton, Fin.prod_univ_two]
      simp [inhomogHiddenInitMeasure, inhomogHiddenStepKernel, Kernel.deterministic_apply, u₂]
    have hnot_eq : ∀ {a b : Bool × Bool}, a ≠ b → Measure.dirac a {b} = 0 := fun h ↦ by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (mt Set.mem_singleton_iff.1 h)]
    have hm1 : (P.map (fun z n ↦ (z n).2)).map (fun y (i : Fin 3) ↦ y i.val) {w₁} = 0 := by
      rw [hpre_eq w₁]
      have hterm : ∀ u : Fin 3 → Bool × Bool, πsnd u = w₁ →
          (P.map fun z (i : Fin 3) ↦ z i.val) {u} = 0 := fun u hu ↦ by
        rw [inhomogMarkovLaw_map_prefix_apply_singleton, Fin.prod_univ_two]
        simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.val_zero, Fin.castSucc_one,
          Fin.succ_one_eq_two, Fin.val_one]
        by_cases h01 : (u 0).1 = false
        · have hu0 : u 0 = (false, false) := Prod.ext h01 (congrFun hu 0)
          by_cases h11 : (u 1).1 = false
          · have hu1 : u 1 = (false, false) := Prod.ext h11 (congrFun hu 1)
            have hk1 : inhomogHiddenStepKernel 1 (u 1) {u 2} = 0 := by
              rw [hu1, inhomogHiddenStepKernel, Kernel.deterministic_apply]
              exact hnot_eq fun h ↦ by
                have hsnd : (u 2).2 = false := by
                  simpa using (congrArg Prod.snd h).symm
                exact Bool.false_ne_true (hsnd.symm.trans (congrFun hu 2))
            simp [hk1]
          · have hk0 : inhomogHiddenStepKernel 0 (u 0) {u 1} = 0 := by
              rw [hu0, inhomogHiddenStepKernel, Kernel.deterministic_apply]
              exact hnot_eq fun h ↦ h11 (congrArg Prod.fst h).symm
            simp [hk0]
        · have hν0 : inhomogHiddenInitMeasure {u 0} = 0 := by
            rw [inhomogHiddenInitMeasure, add_apply, smul_apply, smul_apply,
              hnot_eq fun h ↦ h01 (congrArg Prod.fst h).symm,
              hnot_eq fun h ↦ h01 (congrArg Prod.fst h).symm]; simp
          simp [hν0]
      have hset : πsnd ⁻¹' ({w₁} : Set (Fin 3 → Bool)) =
          (Finset.univ.filter (fun u : Fin 3 → Bool × Bool ↦ πsnd u = w₁) : Set _) := by
        ext u; simp
      rw [hset, ← sum_measure_singleton]
      exact Finset.sum_eq_zero fun u hu ↦ hterm u (Finset.mem_filter.1 hu).2
    have hm1' : ((inhomogMarkovLaw (inhomogHiddenInitMeasure.map Prod.snd) κ).map
        fun y (i : Fin 3) ↦ y i.val) {w₁} = 0 := heq ▸ hm1
    rw [inhomogMarkovLaw_map_prefix_apply_singleton, Fin.prod_univ_two] at hm0 hm1' hm2
    have hνF : (inhomogHiddenInitMeasure.map Prod.snd) {false} = 1 / 2 := by
      rw [Measure.map_apply measurable_snd (measurableSet_singleton false)]
      simp [inhomogHiddenInitMeasure]
    have hνT : (inhomogHiddenInitMeasure.map Prod.snd) {true} = 1 / 2 := by
      rw [Measure.map_apply measurable_snd (measurableSet_singleton true)]
      simp [inhomogHiddenInitMeasure]
    change 1 / 2 ≤ (inhomogHiddenInitMeasure.map Prod.snd) {false} *
        (κ 0 false {false} * κ 1 false {false}) at hm0
    change (inhomogHiddenInitMeasure.map Prod.snd) {false} *
        (κ 0 false {false} * κ 1 false {true}) = 0 at hm1'
    change 1 / 2 ≤ (inhomogHiddenInitMeasure.map Prod.snd) {true} *
        (κ 0 true {false} * κ 1 false {true}) at hm2
    rw [hνF] at hm0 hm1'; rw [hνT] at hm2
    have h00_ne : κ 0 false {false} ≠ 0 := fun h00 ↦ by simp [h00] at hm0
    have h101 : κ 1 false {true} = 0 := by
      rcases mul_eq_zero.1 hm1' with hhalf | hright
      · simp at hhalf
      · exact (mul_eq_zero.1 hright).resolve_left h00_ne
    simp [h101] at hm2

end Witnesses
end PaperLib.ProbabilityTheory
end
end
