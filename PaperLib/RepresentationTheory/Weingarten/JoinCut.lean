module

public import PaperLib.RepresentationTheory.Weingarten.SeriesInvariance

import TauCeti.Data.Fin.Basic

/-!
# Last-Step Join--Cut Linear System and Diagonal-Dominance Uniqueness

This module establishes the last-step join--cut recurrence and linear system for Stanley--Biane
monotone transposition walks on $S_d = \mathrm{Perm}(\mathrm{Fin}\, d)$ and on integer partitions
$\mathcal{P}_d$, together with an explicit part-multiset / part-list join--cut equation and strict
$\ell^\infty$ diagonal-dominance uniqueness over normed fields and $\mathbb{Q}$:

1. **Point-stabilizer restriction and last-step permutation recurrence**: `Equiv.Perm.restrictPerm`
   and `Equiv.Perm.restrictPermPred` restrict permutations fixing the maximum label, splitting
   $r$-step monotone walks by whether the maximum Stanley--Biane label occurs to prove the linear
   system in $\mathbb{N}$, in `PowerSeries R`, and analytically on $\mathbb{R}$ (`|x|(d - 1) < 1`).
2. **Induced and explicit part-level join--cut systems on partitions**: `Equiv.Perm.finPartition`
   packages cycle types in `d.Partition` with $\pm 1$ cycle-count alternation, descending the
   system along any representative map `rep`, and `Nat.Partition.tailContiguousRep` yields the
   explicit part-level join--cut equation via `Nat.Partition.joinErase`, `Nat.Partition.cutErase`,
   `Nat.Partition.eraseOne`, and `Nat.Partition.joinCutNeighborSum`.
3. **Strict $\ell^\infty$ diagonal-dominance uniqueness and rational certification**: maximum-norm
   invertibility and uniqueness on `Equiv.Perm (Fin d) → 𝕜` and `d.Partition → 𝕜` (covering
   $\mathbb{R}$, $\mathbb{C}$, and $\mathbb{Q}$), yielding
   `Nat.Partition.eq_monotoneWalkSeries_of_join_cut_rat`.

## Main declarations

- `Equiv.Perm.finPartition`, `Equiv.Perm.restrictPerm`, `Equiv.Perm.restrictPermPred`:
  `d.Partition`-typed cycle partition and point-stabilizer restrictions to `Fin n` / `Fin (d - 1)`.
- `Equiv.Perm.monotoneWalkCount_succ_one_eq`, `Equiv.Perm.monotoneWalkCount_one_recurrence`,
  `Equiv.Perm.monotoneWalkPowerSeries_sub_X_mul_sum`,
  `Equiv.Perm.monotoneWalkPowerSeries_pred_sub_X_mul_sum`,
  `Equiv.Perm.monotoneWalkSeries_sub_mul_sum`, `Equiv.Perm.monotoneWalkSeries_pred_sub_mul_sum`:
  last-step monotone-walk recurrence on permutations.
- `Equiv.Perm.parts_partition_mul_swap_of_not_sameCycle`, `Nat.Partition.joinErase`,
  `Nat.Partition.cutErase`, `Nat.Partition.eraseOne`, `Nat.Partition.tailContiguousRep`,
  `Nat.Partition.joinCutNeighborSum`, `Nat.Partition.monotoneWalkSeries_sub_mul_sum_rep`,
  `Nat.Partition.monotoneWalkSeries_sub_mul_joinCutNeighborSum`,
  `Nat.Partition.monotoneWalkSeries_sub_mul_join_cut_eq`: induced and part-level join--cut systems.
- `Equiv.Perm.existsUnique_join_cut_solution`, `Equiv.Perm.existsUnique_join_cut_solution_pred`,
  `Nat.Partition.existsUnique_join_cut_rep_solution`,
  `Nat.Partition.existsUnique_join_cut_rep_solution_pred`,
  `Nat.Partition.existsUnique_join_cut_rat_solution_pred`,
  `Nat.Partition.eq_monotoneWalkSeries_of_join_cut_rat`: diagonal-dominance uniqueness and
  rational certification.

## References

* Maciej Dołęga, Jonathan Novak, *Procesi's Conjecture on the Formanek-Weingarten Function is
  False*, arXiv:2203.08714 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

private lemma permCongr_swap_eq {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (a b : α) : e.permCongr (Equiv.swap a b) = Equiv.swap (e a) (e b) := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases eq_or_ne x a with rfl | hxa; · simp
  rcases eq_or_ne x b with rfl | hxb; · simp
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb,
    Equiv.swap_apply_of_ne_of_ne (e.injective.ne hxa) (e.injective.ne hxb)]

namespace Equiv.Perm

/-- Full cycle-type partition $\mathrm{ct}(\sigma) \vdash d$ of `σ : Equiv.Perm (Fin d)`, typed
directly in `d.Partition`. -/
def finPartition' {d : ℕ} (σ : Equiv.Perm (Fin d)) : d.Partition :=
  ⟨σ.partition.parts, σ.partition.parts_pos, σ.partition.parts_sum.trans (Fintype.card_fin d)⟩

/-- Explicit constructor formula for `Equiv.Perm.finPartition`. -/
private theorem finPartition_def {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    σ.finPartition' = ⟨σ.partition.parts, σ.partition.parts_pos,
      σ.partition.parts_sum.trans (Fintype.card_fin d)⟩ := by rfl

@[simp, grind =]
theorem parts_finPartition' {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    σ.finPartition'.parts = σ.partition.parts := by rfl

@[simp, grind =]
theorem finPartition_eq_iff {d : ℕ} {σ τ : Equiv.Perm (Fin d)} :
    σ.finPartition' = τ.finPartition' ↔ σ.partition = τ.partition := by
  rw [Nat.Partition.ext_iff, Nat.Partition.ext_iff, parts_finPartition', parts_finPartition']

theorem finPartition_eq_iff_parts_eq {d : ℕ} {σ : Equiv.Perm (Fin d)} {α : d.Partition} :
    σ.finPartition' = α ↔ σ.partition.parts = α.parts := Nat.Partition.ext_iff

/-- Every `α : d.Partition` is realized as `σ.finPartition` for some `σ : Equiv.Perm (Fin d)`. -/
theorem exists_finPartition_eq {d : ℕ} (α : d.Partition) :
    ∃ σ : Equiv.Perm (Fin d), σ.finPartition' = α := by
  obtain ⟨σ, hσ⟩ := α.exists_perm_partition_eq; exact ⟨σ, Nat.Partition.ext hσ⟩

@[simp, grind =]
theorem monotoneWalkCount_finPartition {d : ℕ} (σ : Equiv.Perm (Fin d)) (r : ℕ) :
    σ.finPartition'.monotoneWalkCount r = monotoneWalkCount r 1 σ :=
  Nat.Partition.monotoneWalkCount_eq_of_parts_eq (α := σ.finPartition') (σ := σ) rfl r

@[simp, grind =]
theorem monotoneWalkPowerSeries_finPartition (R : Type*) [Semiring R] {d : ℕ}
    (σ : Equiv.Perm (Fin d)) :
    σ.finPartition'.monotoneWalkPowerSeries R = monotoneWalkPowerSeries R σ := by ext r; simp

@[simp, grind =]
theorem monotoneWalkSeries_finPartition {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : ℝ) :
    σ.finPartition'.monotoneWalkSeries x = monotoneWalkSeries σ x := by
  simp [monotoneWalkSeries_def, Nat.Partition.monotoneWalkSeries_def]

/-- Right-multiplying `σ : Equiv.Perm (Fin d)` by `Equiv.swap a b` (`a ≠ b`) changes the number of
parts of `σ.finPartition` by $\pm 1$. -/
theorem card_parts_finPartition_mul_swap {d : ℕ} (σ : Equiv.Perm (Fin d)) {a b : Fin d}
    (hab : a ≠ b) :
    (σ * Equiv.swap a b).finPartition'.parts.card = σ.finPartition'.parts.card + 1 ∨
      (σ * Equiv.swap a b).finPartition'.parts.card = σ.finPartition'.parts.card - 1 := by
  simp only [parts_finPartition', ← orbitCount_eq_card_parts_partition]
  by_cases hsc : σ.SameCycle a b
  · exact Or.inl (TauCeti.orbitCount_mul_swap_of_sameCycle hab hsc)
  · have hjoin := TauCeti.orbitCount_mul_swap_add_one_of_not_sameCycle hsc; exact Or.inr (by omega)

/-- Right-multiplying `σ : Equiv.Perm (Fin d)` by `Equiv.swap a b` (`a ≠ b`) strictly changes its
cycle-type partition. -/
theorem finPartition_mul_swap_ne {d : ℕ} (σ : Equiv.Perm (Fin d)) {a b : Fin d} (hab : a ≠ b) :
    (σ * Equiv.swap a b).finPartition' ≠ σ.finPartition' := fun heq ↦ by
  have hcard := congrArg (fun p : d.Partition ↦ p.parts.card) heq
  rcases card_parts_finPartition_mul_swap σ hab with h1 | h2; · omega
  have : Nonempty (Fin d) := ⟨a⟩
  have hpos : 0 < σ.finPartition'.parts.card := by
    rw [parts_finPartition', ← orbitCount_eq_card_parts_partition]; exact σ.orbitCount_pos
  omega

private lemma val_castSucc_lt_of_apply_last {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    (h : σ (Fin.last n) = Fin.last n) (i : Fin n) : (σ i.castSucc).val < n := by
  by_contra hge; refine Fin.castSucc_ne_last i (σ.injective (Fin.ext ?_))
  rw [h, Fin.val_last]; have := (σ i.castSucc).isLt; omega

/-- Restriction $\sigma|_{[n]} \in S_n$ of `σ : Equiv.Perm (Fin (n + 1))` fixing `Fin.last n`. -/
def restrictPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(σ i.castSucc).val, val_castSucc_lt_of_apply_last h i⟩
  invFun i := ⟨(σ⁻¹ i.castSucc).val,
    val_castSucc_lt_of_apply_last (Equiv.Perm.inv_eq_iff_eq.mpr h.symm) i⟩
  left_inv i := Fin.ext <| by
    dsimp only; rw [show (⟨(σ i.castSucc).val, val_castSucc_lt_of_apply_last h i⟩ : Fin n).castSucc
      = σ i.castSucc from Fin.ext rfl, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Fin.val_castSucc]
  right_inv i := Fin.ext <| by
    dsimp only; have hinv := Equiv.Perm.inv_eq_iff_eq.mpr h.symm
    rw [show (⟨(σ⁻¹ i.castSucc).val, val_castSucc_lt_of_apply_last hinv i⟩ : Fin n).castSucc =
      σ⁻¹ i.castSucc from Fin.ext rfl, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Fin.val_castSucc]

@[simp, grind =]
theorem val_restrictPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) (i : Fin n) :
    (restrictPerm σ h i).val = (σ i.castSucc).val := by rfl

@[simp, grind =]
theorem castSucc_restrictPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) (i : Fin n) :
    (restrictPerm σ h i).castSucc = σ i.castSucc := Fin.ext (val_restrictPerm_apply σ h i)

@[simp, grind =]
theorem finSumPerm_restrictPerm_one {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) :
    finSumPerm (restrictPerm σ h) (1 : Equiv.Perm (Fin 1)) = σ :=
  Equiv.Perm.ext fun x ↦ Fin.lastCases
    (by have hlast : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
        rw [hlast, finSumPerm_apply_natAdd, Equiv.Perm.one_apply, ← hlast, h])
    (fun i ↦ by rw [show i.castSucc = Fin.castAdd 1 i from rfl, finSumPerm_apply_castAdd]; exact
      castSucc_restrictPerm_apply σ h i) x

@[simp, grind =]
theorem restrictPerm_finSumPerm_one {n : ℕ} (τ : Equiv.Perm (Fin n))
    (h : finSumPerm τ (1 : Equiv.Perm (Fin 1)) (Fin.last n) = Fin.last n) :
    restrictPerm (finSumPerm τ (1 : Equiv.Perm (Fin 1))) h = τ := by
  ext i; rw [val_restrictPerm_apply, show i.castSucc = Fin.castAdd 1 i from rfl,
    finSumPerm_apply_castAdd]; rfl

@[simp, grind =]
theorem restrictPerm_one {n : ℕ} : restrictPerm (1 : Equiv.Perm (Fin (n + 1))) rfl = 1 := by
  ext; rfl

/-- If `σ : Equiv.Perm (Fin (n + 1))` fixes `Fin.last n`, its cycle-length multiset is `1`
adjoined to that of `restrictPerm σ h`. -/
theorem parts_partition_eq_cons_restrictPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) :
    σ.partition.parts = 1 ::ₘ (restrictPerm σ h).partition.parts := by
  conv_lhs => rw [← finSumPerm_restrictPerm_one σ h]
  have hone : (1 : Equiv.Perm (Fin 1)).partition.parts = {1} := by rw [parts_partition_one]; simp
  rw [parts_partition_finSumPerm, hone, add_comm, Multiset.singleton_add]

@[simp, grind =]
theorem parts_partition_restrictPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) :
    (restrictPerm σ h).partition.parts = σ.partition.parts.erase 1 := by
  rw [parts_partition_eq_cons_restrictPerm σ h, Multiset.erase_cons_head]

/-- Restriction $\sigma|_{[d-1]} \in S_{d-1}$ of `σ : Equiv.Perm (Fin d)` (`1 ≤ d`) fixing
`⟨d - 1, _⟩`. -/
def restrictPermPred {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin d))
    (h : σ ⟨d - 1, by omega⟩ = ⟨d - 1, by omega⟩) : Equiv.Perm (Fin (d - 1)) :=
  let e : Fin d ≃ Fin ((d - 1) + 1) := finCongr (Nat.sub_add_cancel hd).symm
  restrictPerm (e.permCongr σ) (by
    rw [Equiv.permCongr_apply, show e.symm (Fin.last (d - 1)) = ⟨d - 1, by omega⟩ from
      Fin.ext (by simp [e]), h]; exact Fin.ext (by simp [e]))

/-- Explicit transport formula for `Equiv.Perm.restrictPermPred`. -/
theorem restrictPermPred_def {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin d))
    (h : σ ⟨d - 1, by omega⟩ = ⟨d - 1, by omega⟩) :
    let e : Fin d ≃ Fin ((d - 1) + 1) := finCongr (Nat.sub_add_cancel hd).symm
    restrictPermPred hd σ h = restrictPerm (e.permCongr σ) (by
      rw [Equiv.permCongr_apply, show e.symm (Fin.last (d - 1)) = ⟨d - 1, by omega⟩ from
        Fin.ext (by simp [e]), h]; exact Fin.ext (by simp [e])) := by rfl

@[simp, grind =]
theorem val_restrictPermPred_apply {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin d))
    (h : σ ⟨d - 1, by omega⟩ = ⟨d - 1, by omega⟩) (i : Fin (d - 1)) :
    (restrictPermPred hd σ h i).val = (σ ⟨i.val, by omega⟩).val := by rfl

/-! ### Part (1): Last-step monotone-walk recurrence on `Equiv.Perm` -/

private lemma finSumPerm_one_swap_castSucc {n : ℕ} (a b : Fin n) :
    finSumPerm (Equiv.swap a b) (1 : Equiv.Perm (Fin 1)) = Equiv.swap a.castSucc b.castSucc :=
  Equiv.Perm.ext fun x ↦ Fin.lastCases
    (by have hlast : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
        rw [hlast, finSumPerm_apply_natAdd, Equiv.Perm.one_apply, ← hlast,
          Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm (Fin.castSucc_ne_last b).symm])
    (fun i ↦ by
      rw [show i.castSucc = Fin.castAdd 1 i from rfl, finSumPerm_apply_castAdd]
      change (Equiv.swap a b i).castSucc = Equiv.swap a.castSucc b.castSucc i.castSucc
      rcases eq_or_ne i a with rfl | hia; · simp
      rcases eq_or_ne i b with rfl | hib; · simp
      rw [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne
        ((Fin.castSucc_injective n).ne hia) ((Fin.castSucc_injective n).ne hib)]) x

private lemma apply_last_and_restrictPerm_of_label_lt {n : ℕ} {g : Equiv.Perm (Fin (n + 1))}
    (hg : g.IsSwap) (hlt : stanleyBianeLabel g < n) :
    ∃ hg_fix : g (Fin.last n) = Fin.last n, (restrictPerm g hg_fix).IsSwap ∧
      stanleyBianeLabel (restrictPerm g hg_fix) = stanleyBianeLabel g := by
  obtain ⟨⟨a, b⟩, ⟨hab, hgeq, hb⟩, -⟩ := existsUnique_lt_swap_eq_of_isSwap hg
  dsimp only at hab hgeq hb; subst hgeq
  have hb_lt : b.val < n := by omega
  have ha_lt : a.val < n := lt_trans (Fin.lt_def.mp hab) hb_lt
  have hfix : Equiv.swap a b (Fin.last n) = Fin.last n := Equiv.swap_apply_of_ne_of_ne
    (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
  let a₀ : Fin n := ⟨a.val, ha_lt⟩; let b₀ : Fin n := ⟨b.val, hb_lt⟩
  have hres : restrictPerm (Equiv.swap a b) hfix = Equiv.swap a₀ b₀ := by
    ext i; rw [val_restrictPerm_apply, show Equiv.swap a b = Equiv.swap a₀.castSucc b₀.castSucc
      from rfl, ← finSumPerm_one_swap_castSucc a₀ b₀, show i.castSucc = Fin.castAdd 1 i from rfl,
      finSumPerm_apply_castAdd]; rfl
  have hab₀ : a₀ < b₀ := Fin.lt_def.mpr (Fin.lt_def.mp hab)
  exact ⟨hfix, hres ▸ Equiv.Perm.swap_isSwap_iff.mpr hab₀.ne,
    by rw [hres, stanleyBianeLabel_swap_of_lt hab₀, stanleyBianeLabel_swap_of_lt hab]⟩

private lemma prod_apply_last_of_forall_label_lt {n : ℕ} :
    ∀ {L : List (Equiv.Perm (Fin (n + 1)))},
      (∀ g ∈ L, g.IsSwap) → (∀ g ∈ L, stanleyBianeLabel g < n) → L.prod (Fin.last n) = Fin.last n
  | [], _, _ => rfl
  | g :: L, hsw, hlt => by
    rw [List.prod_cons, Equiv.Perm.mul_apply,
      prod_apply_last_of_forall_label_lt (fun u hu ↦ hsw u (List.mem_cons_of_mem _ hu))
        (fun u hu ↦ hlt u (List.mem_cons_of_mem _ hu)),
      (apply_last_and_restrictPerm_of_label_lt (hsw g List.mem_cons_self)
        (hlt g List.mem_cons_self)).1]

private lemma card_swapSteps_label_lt {n : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    let A := {L : List (Equiv.Perm (Fin (n + 1))) //
      L.length = r ∧ IsMonotoneSwapSteps L ∧ L.prod = σ}
    let _ : Fintype A := Fintype.ofEquiv _ (monotoneCayleyWalkEquivSwapSteps r 1 σ)
    Fintype.card {L : A // ∀ g ∈ L.val, stanleyBianeLabel g < n} =
      if h : σ (Fin.last n) = Fin.last n then monotoneWalkCount r 1 (restrictPerm σ h) else 0 := by
  classical
  intro A _; split_ifs with h
  · let S := {L₀ : List (Equiv.Perm (Fin n)) //
      L₀.length = r ∧ IsMonotoneSwapSteps L₀ ∧ L₀.prod = restrictPerm σ h}
    let _ : Fintype S := Fintype.ofEquiv _
      ((monotoneCayleyWalkEquivSwapSteps r 1 (restrictPerm σ h)).trans
        (Equiv.subtypeEquivRight fun _ ↦ by simp))
    have hcardS : Fintype.card S = monotoneWalkCount r 1 (restrictPerm σ h) := by
      rw [monotoneWalkCount_one_eq_natCard_swapSteps, ← Nat.card_eq_fintype_card]
    rw [← hcardS]; symm
    let ι := (finSumPermHom n 1).comp (MonoidHom.inl _ _)
    have hι_eq : ∀ τ₀ : Equiv.Perm (Fin n), ι τ₀ = finSumPerm τ₀ 1 := fun τ₀ ↦ by simp [ι]
    have hι_inj : Function.Injective ι := fun τ₁ τ₂ heq ↦ Equiv.Perm.ext fun i ↦
      Fin.castAdd_injective n 1 <| by
        have hcon := Equiv.Perm.congr_fun heq (Fin.castAdd 1 i)
        simpa only [hι_eq, finSumPerm_apply_castAdd] using hcon
    have hι_swap : ∀ {τ₀ : Equiv.Perm (Fin n)}, τ₀.IsSwap → (ι τ₀).IsSwap ∧
        stanleyBianeLabel (ι τ₀) = stanleyBianeLabel τ₀ ∧ stanleyBianeLabel (ι τ₀) < n := by
      rintro _ ⟨a, b, hab, rfl⟩; have hne := (Fin.castSucc_injective n).ne hab
      rw [hι_eq, finSumPerm_one_swap_castSucc]
      have hlab : stanleyBianeLabel (Equiv.swap a.castSucc b.castSucc) =
          stanleyBianeLabel (Equiv.swap a b) := by
        rw [stanleyBianeLabel_swap hne, stanleyBianeLabel_swap hab]; rfl
      exact ⟨Equiv.Perm.swap_isSwap_iff.mpr hne, hlab,
        hlab ▸ stanleyBianeLabel_lt_of_isSwap (Equiv.Perm.swap_isSwap_iff.mpr hab)⟩
    refine Fintype.card_of_bijective (f := fun L₀ : S ↦ by
      obtain ⟨hsw₀, hp₀⟩ := isMonotoneSwapSteps_iff.mp L₀.property.2.1
      refine ⟨⟨L₀.val.map ι, by simp [L₀.property.1], isMonotoneSwapSteps_iff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro g hg; obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hg; exact (hι_swap (hsw₀ τ₀ hτ₀)).1
      · rw [List.map_map, Function.comp_def]
        rwa [List.map_congr_left fun τ₀ hτ₀ ↦ (hι_swap (hsw₀ τ₀ hτ₀)).2.1]
      · rw [← map_list_prod, L₀.property.2.2, hι_eq]; exact finSumPerm_restrictPerm_one σ h
      · intro g hg; obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hg
        exact (hι_swap (hsw₀ τ₀ hτ₀)).2.2) ⟨?_, ?_⟩
    · intro L₀ L₁ heq; exact Subtype.ext ((List.map_injective_iff.mpr hι_inj)
        (congrArg (fun x : {L : A // _} ↦ x.val.val) heq))
    · intro L; obtain ⟨hsw, hp⟩ := isMonotoneSwapSteps_iff.mp L.val.property.2.1
      let unlift : {g // g ∈ L.val.val} → Equiv.Perm (Fin n) := fun g ↦
        restrictPerm g.val (apply_last_and_restrictPerm_of_label_lt (hsw g.val g.property)
            (L.property g.val g.property)).1
      let L₀ := L.val.val.attach.map unlift
      have hmap : L₀.map ι = L.val.val := by
        simp only [L₀, List.map_map, Function.comp_def, hι_eq]
        conv_rhs => rw [← List.attach_map_subtype_val L.val.val]
        exact List.map_congr_left fun g _ ↦ finSumPerm_restrictPerm_one g.val _
      refine ⟨⟨L₀, by simp [L₀, L.val.property.1], isMonotoneSwapSteps_iff.mpr ⟨?_, ?_⟩, ?_⟩,
        Subtype.ext (Subtype.ext hmap)⟩
      · intro τ₀ hτ₀; obtain ⟨g, _, rfl⟩ := List.mem_map.mp hτ₀
        exact (apply_last_and_restrictPerm_of_label_lt (hsw g.val g.property)
            (L.property g.val g.property)).2.1
      · have hlab : L₀.map stanleyBianeLabel = L.val.val.map stanleyBianeLabel := by
          simp only [L₀, List.map_map, Function.comp_def]
          conv_rhs => rw [← List.attach_map_subtype_val L.val.val, List.map_map, Function.comp_def]
          exact List.map_congr_left fun (g : {g // g ∈ L.val.val}) _ ↦
            (apply_last_and_restrictPerm_of_label_lt (hsw g.val g.property)
                (L.property g.val g.property)).2.2
        rwa [hlab]
      · apply hι_inj; rw [map_list_prod, hmap, L.val.property.2.2, hι_eq]
        exact (finSumPerm_restrictPerm_one σ h).symm
  · refine Fintype.card_eq_zero_iff.mpr ⟨fun L ↦ h ?_⟩
    rw [← L.val.property.2.2]; exact prod_apply_last_of_forall_label_lt (isMonotoneSwapSteps_iff.mp
      L.val.property.2.1).1 L.property

/-- **Last-step recurrence for `Equiv.Perm.monotoneWalkCount` at length `r + 1`** on `Fin (n + 1)`.
-/
theorem monotoneWalkCount_succ_one_eq {n : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    monotoneWalkCount (r + 1) 1 σ =
      (if h : σ (Fin.last n) = Fin.last n then
        monotoneWalkCount (r + 1) 1 (restrictPerm σ h) else 0) +
        ∑ i : Fin n, monotoneWalkCount r 1 (σ * Equiv.swap i.castSucc (Fin.last n)) := by
  classical
  let A := {L : List (Equiv.Perm (Fin (n + 1))) //
    L.length = r + 1 ∧ IsMonotoneSwapSteps L ∧ L.prod = σ}
  let _ : Fintype A := Fintype.ofEquiv _ (monotoneCayleyWalkEquivSwapSteps (r + 1) 1 σ)
  let P : A → Prop := fun L ↦ ∀ g ∈ L.val, stanleyBianeLabel g < n
  have hsplit : Fintype.card A = Fintype.card {L : A // P L} + Fintype.card {L : A // ¬ P L} := by
    rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl P).symm
  rw [monotoneWalkCount_one_eq_natCard_swapSteps, Nat.card_eq_fintype_card]
  change Fintype.card A = _; rw [hsplit, card_swapSteps_label_lt (r + 1) σ]; congr 1
  let Fiber (i : Fin n) := {init : List (Equiv.Perm (Fin (n + 1))) //
    init.length = r ∧ IsMonotoneSwapSteps init ∧
      init.prod = σ * Equiv.swap i.castSucc (Fin.last n)}
  let _ (i : Fin n) : Fintype (Fiber i) := Fintype.ofEquiv _
    ((monotoneCayleyWalkEquivSwapSteps r 1 (σ * Equiv.swap i.castSucc (Fin.last n))).trans
      (Equiv.subtypeEquivRight fun _ ↦ by simp))
  have hfib : ∀ i : Fin n,
      Fintype.card (Fiber i) = monotoneWalkCount r 1 (σ * Equiv.swap i.castSucc (Fin.last n)) :=
    fun i ↦ by rw [monotoneWalkCount_one_eq_natCard_swapSteps, ← Nat.card_eq_fintype_card]
  simp_rw [← hfib]; rw [← Fintype.card_sigma]; symm
  refine Fintype.card_of_bijective (f := fun q : Σ i : Fin n, Fiber i ↦ by
    let τ := Equiv.swap q.1.castSucc (Fin.last n)
    have hτ : τ.IsSwap := Equiv.Perm.swap_isSwap_iff.mpr (Fin.castSucc_ne_last q.1)
    have hlab : stanleyBianeLabel τ = n := stanleyBianeLabel_swap_of_lt (Fin.castSucc_lt_last q.1)
    refine ⟨⟨q.2.val ++ [τ], by simp [q.2.property.1], isMonotoneSwapSteps_concat.mpr
        ⟨q.2.property.2.1, hτ,
      fun g hg ↦ ?_⟩, ?_⟩, fun hall ↦ ?_⟩
    · rw [hlab]
      have := stanleyBianeLabel_lt_of_isSwap
          ((isMonotoneSwapSteps_iff.mp q.2.property.2.1).1 g hg); omega
    · rw [List.prod_append, List.prod_singleton, q.2.property.2.2, mul_assoc, Equiv.swap_mul_self,
        mul_one]
    · have hlt := hall τ (by simp); rw [hlab] at hlt; omega) ⟨?_, ?_⟩
  · rintro ⟨i₁, init₁⟩ ⟨i₂, init₂⟩ heq
    have hlist : init₁.val ++ [Equiv.swap i₁.castSucc (Fin.last n)] =
        init₂.val ++ [Equiv.swap i₂.castSucc (Fin.last n)] :=
      congrArg (fun x : {L : A // _} ↦ x.val.val) heq
    obtain ⟨hinit, hsw'⟩ := List.append_inj hlist (init₁.property.1.trans init₂.property.1.symm)
    have hi : i₁ = i₂ := Fin.castSucc_injective n <| by
      have hsw := List.singleton_inj.mp hsw'
      simpa using congrArg (fun π : Equiv.Perm (Fin (n + 1)) ↦ π (Fin.last n)) hsw
    subst hi; exact congrArg (Sigma.mk i₁) (Subtype.ext hinit)
  · rintro ⟨⟨L, hlen, hmono, hprod⟩, hnotP⟩
    have hne : L ≠ [] := fun h0 ↦ by simp [h0] at hlen
    have hcat : L.dropLast ++ [L.getLast hne] = L := List.dropLast_append_getLast hne
    obtain ⟨hm_init, hτ, hle_τ⟩ := isMonotoneSwapSteps_concat.mp (hcat.symm ▸ hmono)
    have hlab_n : stanleyBianeLabel (L.getLast hne) = n := by
      have := stanleyBianeLabel_lt_of_isSwap hτ; by_contra hne_n
      have hlt_n : stanleyBianeLabel (L.getLast hne) < n := by omega
      refine hnotP fun g hg ↦ ?_; change g ∈ L at hg; rw [← hcat] at hg
      exact (List.mem_append.mp hg).elim (fun h1 ↦ lt_of_le_of_lt (hle_τ g h1) hlt_n)
        fun h2 ↦ (List.mem_singleton.mp h2) ▸ hlt_n
    obtain ⟨⟨a, b⟩, ⟨hab, hτ_eq, hb⟩, -⟩ := existsUnique_lt_swap_eq_of_isSwap hτ
    dsimp only at hab hτ_eq hb
    have hbl : b = Fin.last n := Fin.ext (hb.trans hlab_n)
    let i : Fin n := ⟨a.val, by rw [hbl] at hab; exact Fin.lt_def.mp hab⟩
    have hswap_eq : L.getLast hne = Equiv.swap i.castSucc (Fin.last n) := by rw [hτ_eq, hbl]; rfl
    have hprod_init : L.dropLast.prod = σ * Equiv.swap i.castSucc (Fin.last n) := by
      have hp : L.dropLast.prod * Equiv.swap i.castSucc (Fin.last n) = σ := by
        simpa only [List.prod_append, List.prod_singleton, hswap_eq] using
          (congrArg List.prod hcat).trans hprod
      rw [← hp, mul_assoc, Equiv.swap_mul_self, mul_one]
    exact ⟨⟨i, ⟨L.dropLast, by simp [hlen], hm_init, hprod_init⟩⟩,
      Subtype.ext (Subtype.ext (hswap_eq ▸ hcat))⟩

/-- Combined `r : ℕ` last-step recurrence for `Equiv.Perm.monotoneWalkCount` on `Fin (n + 1)`. -/
theorem monotoneWalkCount_one_recurrence {n : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    monotoneWalkCount r 1 σ =
      (if h : σ (Fin.last n) = Fin.last n then monotoneWalkCount r 1 (restrictPerm σ h) else 0) +
        if r = 0 then 0
        else ∑ i : Fin n, monotoneWalkCount (r - 1) 1 (σ * Equiv.swap i.castSucc (Fin.last n)) := by
  rcases r with _ | r
  · simp only [↓reduceIte, add_zero]
    by_cases h : σ (Fin.last n) = Fin.last n
    · rw [dite_eq_left h, monotoneWalkCount_zero, monotoneWalkCount_zero]
      have hiff : (1 = σ) ↔ (1 = restrictPerm σ h) :=
        ⟨fun h1 ↦ by subst h1; exact restrictPerm_one.symm,
         fun h2 ↦ by simpa using congrArg (finSumPerm · (1 : Equiv.Perm (Fin 1))) h2⟩
      simp [hiff]
    · rw [dite_eq_right h, monotoneWalkCount_zero,
        ite_eq_right (fun h1 : 1 = σ ↦ h (by simp [← h1]))]
  · simpa using monotoneWalkCount_succ_one_eq r σ

/-- **Formal power-series join--cut linear system on $S_{n+1}$** over any commutative ring `R`. -/
theorem monotoneWalkPowerSeries_sub_X_mul_sum (R : Type*) [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) :
    monotoneWalkPowerSeries R σ - PowerSeries.X *
        ∑ i : Fin n, monotoneWalkPowerSeries R (σ * Equiv.swap i.castSucc (Fin.last n)) =
      if h : σ (Fin.last n) = Fin.last n then
        monotoneWalkPowerSeries R (restrictPerm σ h) else 0 := by
  ext (_ | r)
  · have h0 := monotoneWalkCount_one_recurrence 0 σ; simp only [↓reduceIte, add_zero] at h0
    rw [map_sub, coeff_monotoneWalkPowerSeries, PowerSeries.coeff_zero_X_mul, sub_zero, h0]
    split_ifs <;> simp
  · rw [map_sub, coeff_monotoneWalkPowerSeries, PowerSeries.coeff_succ_X_mul, map_sum,
      monotoneWalkCount_succ_one_eq r σ, Nat.cast_add, Nat.cast_sum]
    simp only [coeff_monotoneWalkPowerSeries]
    split_ifs with h
    · rw [coeff_monotoneWalkPowerSeries]; ring
    · simp

/-- **Analytic join--cut linear system on $S_{n+1}$** for `|x| * (n : ℝ) < 1`. -/
theorem monotoneWalkSeries_sub_mul_sum {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) {x : ℝ}
    (hx : |x| * (n : ℝ) < 1) :
    monotoneWalkSeries σ x -
        x * ∑ i : Fin n, monotoneWalkSeries (σ * Equiv.swap i.castSucc (Fin.last n)) x =
      if h : σ (Fin.last n) = Fin.last n then monotoneWalkSeries (restrictPerm σ h) x else 0 := by
  have hx_succ : |x| * (((n + 1 : ℕ) : ℝ) - 1) < 1 := by
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hx
  have hx_sub : |x| * ((n : ℝ) - 1) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg x)) hx
  have hsum_σ : Summable fun r : ℕ ↦ (monotoneWalkCount r 1 σ : ℝ) * x ^ r := by
    simpa only [← monotoneWalkCount_finPartition] using
      σ.finPartition'.summable_monotoneWalkCount_mul_pow hx_succ
  have hsum_nb : ∀ i : Fin n, Summable fun r : ℕ ↦
      (monotoneWalkCount r 1 (σ * Equiv.swap i.castSucc (Fin.last n)) : ℝ) * x ^ r := fun i ↦ by
    simpa only [← monotoneWalkCount_finPartition] using
      (σ * Equiv.swap i.castSucc (Fin.last n)).finPartition'.summable_monotoneWalkCount_mul_pow
        hx_succ
  have h0 := monotoneWalkCount_one_recurrence 0 σ; simp only [↓reduceIte, add_zero] at h0
  rw [monotoneWalkSeries_def, hsum_σ.tsum_eq_zero_add]
  have hfn_nb : (fun r : ℕ ↦ ((∑ i : Fin n,
          monotoneWalkCount r 1 (σ * Equiv.swap i.castSucc (Fin.last n)) : ℕ) : ℝ) * x ^ (r + 1)) =
      fun r : ℕ ↦ x * ∑ i : Fin n,
        (monotoneWalkCount r 1 (σ * Equiv.swap i.castSucc (Fin.last n)) : ℝ) * x ^ r := by
    funext r; rw [Nat.cast_sum, pow_succ', ← mul_assoc, mul_comm _ x, mul_assoc, Finset.sum_mul]
  have hsum_res : Summable fun r : ℕ ↦ ((if h : σ (Fin.last n) = Fin.last n then
        monotoneWalkCount (r + 1) 1 (restrictPerm σ h) else 0 : ℕ) : ℝ) * x ^ (r + 1) := by
    split_ifs with h
    · have hs : Summable fun r : ℕ ↦ (monotoneWalkCount r 1 (restrictPerm σ h) : ℝ) * x ^ r := by
        simpa only [← monotoneWalkCount_finPartition] using
          (restrictPerm σ h).finPartition'.summable_monotoneWalkCount_mul_pow hx_sub
      exact (summable_nat_add_iff 1).mpr hs
    · simp
  have hsum_tot_nb : Summable fun r : ℕ ↦
      ((∑ i : Fin n, monotoneWalkCount r 1 (σ * Equiv.swap i.castSucc (Fin.last n)) : ℕ) : ℝ) *
        x ^ (r + 1) := by rw [hfn_nb]; exact (summable_sum fun i _ ↦ hsum_nb i).mul_left x
  simp_rw [monotoneWalkCount_succ_one_eq _ σ, Nat.cast_add, add_mul]
  rw [hsum_res.tsum_add hsum_tot_nb, hfn_nb, tsum_mul_left,
    Summable.tsum_finsetSum fun i _ ↦ hsum_nb i, pow_zero, mul_one, h0]
  simp_rw [← monotoneWalkSeries_def]
  split_ifs with h
  · have hs : Summable fun r : ℕ ↦ (monotoneWalkCount r 1 (restrictPerm σ h) : ℝ) * x ^ r := by
      simpa only [← monotoneWalkCount_finPartition] using
        (restrictPerm σ h).finPartition'.summable_monotoneWalkCount_mul_pow hx_sub
    rw [monotoneWalkSeries_def (restrictPerm σ h), hs.tsum_eq_zero_add, pow_zero, mul_one]; ring
  · simp

private lemma permCongr_pred_props {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin d)) :
    let e : Fin d ≃ Fin ((d - 1) + 1) := finCongr (Nat.sub_add_cancel hd).symm
    (∀ i : Fin (d - 1), e.permCongr σ * Equiv.swap i.castSucc (Fin.last (d - 1)) =
      e.permCongr (σ * Equiv.swap (⟨i.val, by omega⟩ : Fin d) ⟨d - 1, by omega⟩)) ∧
      ((e.permCongr σ) (Fin.last (d - 1)) = Fin.last (d - 1) ↔
        σ ⟨d - 1, by omega⟩ = ⟨d - 1, by omega⟩) := by
  intro e; refine ⟨fun i ↦ ?_, ?_⟩
  · change e.permCongrHom σ * _ = e.permCongrHom (σ * _)
    rw [map_mul, Equiv.permCongrHom_coe, permCongr_swap_eq]; rfl
  · rw [Equiv.permCongr_apply,
      show e.symm (Fin.last (d - 1)) = ⟨d - 1, by omega⟩ from Fin.ext (by simp [e]),
      ← show e ⟨d - 1, by omega⟩ = Fin.last (d - 1) from Fin.ext (by simp [e]), e.injective.eq_iff]

private lemma monotoneWalkPowerSeries_permCongr (R : Type*) [Semiring R] {d₁ d₂ : ℕ}
    (e : Fin d₁ ≃ Fin d₂) (σ : Equiv.Perm (Fin d₁)) :
    monotoneWalkPowerSeries R (e.permCongr σ) = monotoneWalkPowerSeries R σ := by
  ext r; rw [coeff_monotoneWalkPowerSeries, coeff_monotoneWalkPowerSeries]
  exact congrArg Nat.cast (monotoneWalkCount_eq_of_parts_partition_eq r
    (parts_partition_permCongr e σ))

private lemma monotoneWalkSeries_permCongr {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂)
    (σ : Equiv.Perm (Fin d₁)) (x : ℝ) :
    monotoneWalkSeries (e.permCongr σ) x = monotoneWalkSeries σ x := by
  rw [monotoneWalkSeries_def, monotoneWalkSeries_def]
  exact tsum_congr fun r ↦ congrArg (· * x ^ r) <| congrArg Nat.cast
    (monotoneWalkCount_eq_of_parts_partition_eq r (parts_partition_permCongr e σ))

/-- **Formal power-series join--cut linear system on $S_d$ (`1 ≤ d`).** -/
theorem monotoneWalkPowerSeries_pred_sub_X_mul_sum (R : Type*) [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (σ : Equiv.Perm (Fin d)) :
    monotoneWalkPowerSeries R σ - PowerSeries.X * ∑ i : Fin (d - 1),
        monotoneWalkPowerSeries R
          (σ * Equiv.swap (⟨i.val, by omega⟩ : Fin d) ⟨d - 1, by omega⟩) =
      if h : σ ⟨d - 1, by omega⟩ = ⟨d - 1, by omega⟩ then
        monotoneWalkPowerSeries R (restrictPermPred hd σ h) else 0 := by
  obtain ⟨hsw, hcond⟩ := permCongr_pred_props hd σ
  let e : Fin d ≃ Fin ((d - 1) + 1) := finCongr (Nat.sub_add_cancel hd).symm
  have hmain := monotoneWalkPowerSeries_sub_X_mul_sum R (e.permCongr σ)
  rw [monotoneWalkPowerSeries_permCongr, Finset.sum_congr rfl fun i _ ↦ by
    rw [hsw i, monotoneWalkPowerSeries_permCongr]] at hmain; rw [hmain]
  by_cases h : σ ⟨d - 1, by omega⟩ = ⟨d - 1, by omega⟩
  · rw [dite_eq_left (hcond.mpr h), dite_eq_left h, restrictPermPred_def]
  · rw [dite_eq_right (mt hcond.mp h), dite_eq_right h]

/-- **Analytic join--cut linear system on $S_d$ (`1 ≤ d`)** for `|x| * ((d : ℝ) - 1) < 1`. -/
theorem monotoneWalkSeries_pred_sub_mul_sum {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin d))
    {x : ℝ} (hx : |x| * ((d : ℝ) - 1) < 1) :
    monotoneWalkSeries σ x - x * ∑ i : Fin (d - 1),
        monotoneWalkSeries (σ * Equiv.swap (⟨i.val, by omega⟩ : Fin d) ⟨d - 1, by omega⟩) x =
      if h : σ ⟨d - 1, by omega⟩ = ⟨d - 1, by omega⟩ then
        monotoneWalkSeries (restrictPermPred hd σ h) x else 0 := by
  obtain ⟨hsw, hcond⟩ := permCongr_pred_props hd σ
  let e : Fin d ≃ Fin ((d - 1) + 1) := finCongr (Nat.sub_add_cancel hd).symm
  have hx' : |x| * ((d - 1 : ℕ) : ℝ) < 1 := by rwa [Nat.cast_sub hd, Nat.cast_one]
  have hmain := monotoneWalkSeries_sub_mul_sum (e.permCongr σ) hx'
  rw [monotoneWalkSeries_permCongr, Finset.sum_congr rfl fun i _ ↦ by
    rw [hsw i, monotoneWalkSeries_permCongr]] at hmain; rw [hmain]
  by_cases h : σ ⟨d - 1, by omega⟩ = ⟨d - 1, by omega⟩
  · rw [dite_eq_left (hcond.mpr h), dite_eq_left h, restrictPermPred_def]
  · rw [dite_eq_right (mt hcond.mp h), dite_eq_right h]

/-- **General cycle-join multiset formula:** if `a` and `b` lie in distinct `σ`-cycles on a finite
type `α`, right-multiplying `σ` by `Equiv.swap a b` merges their cycles while preserving all other
cycles. -/
theorem parts_partition_mul_swap_of_not_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {a b : α} (hab : ¬ σ.SameCycle a b) :
    (σ * Equiv.swap a b).partition.parts =
      (Function.minimalPeriod σ a + Function.minimalPeriod σ b) ::ₘ
        ((σ.partition.parts.erase (Function.minimalPeriod σ a)).erase
          (Function.minimalPeriod σ b)) := by
  let Q := Quotient (SameCycle.setoid σ)
  let _ : DecidableEq Q := Classical.decEq Q; let _ : Fintype Q := Fintype.ofFinite Q
  let m : α → Q := Quotient.mk (SameCycle.setoid σ)
  have hm : ∀ x y, σ.SameCycle x y ↔ m x = m y :=
    fun _ _ ↦ (Quotient.eq (r := SameCycle.setoid σ)).symm
  let len : Q → ℕ := Quotient.lift (Function.minimalPeriod σ) fun _ _ h ↦ h.minimalPeriod_eq
  have hlen_card : ∀ q : Q, (Finset.univ.filter fun x ↦ m x = q).card = len q := fun q ↦ by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    have hset : (Finset.univ.filter fun x ↦ m x = m z) = Finset.univ.filter (σ.SameCycle · z) := by
      ext x; simp [hm]
    rw [hset, ← Set.ncard_coe_finset, show (↑(Finset.univ.filter (σ.SameCycle · z)) : Set α) =
      {x | σ.SameCycle z x} from by
        ext x; exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))).trans
          ⟨SameCycle.symm, SameCycle.symm⟩, ncard_setOf_sameCycle]; rfl
  let qa := m a; let qb := m b
  have hqne : qa ≠ qb := fun h ↦ hab ((hm a b).mpr h)
  let U : Finset Q := (Finset.univ.erase qa).erase qb
  have huniv_val : (Finset.univ : Finset Q).val = qa ::ₘ qb ::ₘ U.val := by
    rw [← Finset.insert_erase (Finset.mem_univ qa),
      Finset.insert_val_of_notMem (Finset.notMem_erase qa _),
      ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hqne.symm, Finset.mem_univ qb⟩),
      Finset.insert_val_of_notMem (Finset.notMem_erase qb _)]
  have hσ_parts : σ.partition.parts = len qa ::ₘ len qb ::ₘ U.val.map len := by
    rw [← fullCycleType_def, fullCycleType_eq_map_univ σ (Equiv.refl Q) (f := len) (fun _ ↦ rfl),
      huniv_val, Multiset.map_cons, Multiset.map_cons]
  let σ' := σ * Equiv.swap a b; let Q' := Quotient (SameCycle.setoid σ')
  let _ : Fintype Q' := Fintype.ofFinite Q'
  let m' : α → Q := fun x ↦ if m x = qb then qa else m x
  have hm' : ∀ x y, σ'.SameCycle x y ↔ m' x = m' y := fun x y ↦ by
    rw [sameCycle_mul_swap_iff_of_not_sameCycle hab, hm x y, hm x a, hm x b, hm y a, hm y b]
    dsimp only [m']; split_ifs with hxb hyb hyb
    · exact iff_of_true (Or.inl (hxb.trans hyb.symm)) rfl
    · exact ⟨fun h ↦ h.elim (fun hxy ↦ (hyb (hxy.symm.trans hxb)).elim)
        fun ⟨_, h2⟩ ↦ (h2.resolve_right hyb).symm, fun h ↦ Or.inr ⟨Or.inr hxb, Or.inl h.symm⟩⟩
    · exact ⟨fun h ↦ h.elim (fun hxy ↦ (hxb (hxy.trans hyb)).elim)
        fun ⟨h1, _⟩ ↦ h1.resolve_right hxb, fun h ↦ Or.inr ⟨Or.inl h, Or.inr hyb⟩⟩
    · exact ⟨fun h ↦ h.elim id fun ⟨h1, h2⟩ ↦
        (h1.resolve_right hxb).trans (h2.resolve_right hyb).symm, Or.inl⟩
  let S' : Finset Q := insert qa U
  let toS' : α → ↥S' := fun x ↦ ⟨m' x, by
    simp only [S', U, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true, m']
    split_ifs with hxb; · exact Or.inl rfl
    exact if hxa : m x = qa then Or.inl hxa else Or.inr ⟨hxb, hxa⟩⟩
  have he' : Function.Bijective (Quotient.lift toS' fun x y hxy ↦ Subtype.ext ((hm' x y).mp hxy)) :=
    ⟨fun q₁ q₂ h ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
      exact (Quotient.eq (r := SameCycle.setoid σ')).mpr ((hm' x y).mpr (congrArg Subtype.val h)),
     fun ⟨q, hq⟩ ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hqU
      · exact ⟨Quotient.mk _ a, Subtype.ext (by simp [toS', m', qa, hqne])⟩
      · obtain ⟨x, hx⟩ := Quotient.exists_rep q
        have hxb : m x ≠ qb := by change ⟦x⟧ ≠ qb; rw [hx]; exact (Finset.mem_erase.mp hqU).1
        refine ⟨Quotient.mk _ x, Subtype.ext ?_⟩
        simp only [Quotient.lift_mk]; dsimp only [toS', m']; rw [ite_eq_right hxb]; exact hx⟩
  let e' : Q' ≃ ↥S' := Equiv.ofBijective _ he'
  let len' : ↥S' → ℕ := fun q ↦ if q.val = qa then len qa + len qb else len q.val
  have hlen' : ∀ z : α, len' (e' (Quotient.mk _ z)) = Function.minimalPeriod σ' z := fun z ↦ by
    have hcard : Function.minimalPeriod σ' z = (Finset.univ.filter fun x ↦ m' x = m' z).card := by
      rw [← ncard_setOf_sameCycle, ← Set.ncard_coe_finset (Finset.univ.filter fun x ↦ m' x = m' z)]
      congr 1; ext x; simp [hm', eq_comm]
    rw [hcard]; change (if m' z = qa then len qa + len qb else len (m' z)) = _
    by_cases hza : m' z = qa
    · rw [ite_eq_left hza, ← hlen_card qa, ← hlen_card qb]
      have hsplit : (Finset.univ.filter fun x ↦ m' x = qa) =
          (Finset.univ.filter fun x ↦ m x = qa) ∪ (Finset.univ.filter fun x ↦ m x = qb) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, m']
        by_cases hxb : m x = qb <;> simp [hxb]
      rw [hza, hsplit, Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hqne (h1.symm.trans h2))]
    · rw [ite_eq_right hza, ← hlen_card (m' z)]
      have hzb : m z ≠ qb := fun h ↦ hza (by simp [m', h])
      have hm'z : m' z = m z := by simp [m', hzb]
      rw [hm'z]; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, m']
      by_cases hxb : m x = qb <;> simp [hxb, show qa ≠ m z from fun h ↦ hza (hm'z.trans h.symm),
        show qb ≠ m z from hzb.symm]
  rw [← fullCycleType_def, fullCycleType_eq_map_univ σ' e' (f := len') hlen']
  have hval : (Finset.univ : Finset ↥S').val.map len' = S'.val.map
      (fun q ↦ if q = qa then len qa + len qb else len q) := by
    rw [Finset.univ_eq_attach, Finset.attach_val]
    exact Multiset.attach_map_val' S'.val (fun q ↦ if q = qa then len qa + len qb else len q)
  rw [hval, show S'.val = qa ::ₘ U.val from Finset.insert_val_of_notMem (by simp [U]),
    Multiset.map_cons, ite_eq_left rfl, Multiset.map_congr rfl fun q hq ↦
      ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1, hσ_parts]
  change (len qa + len qb) ::ₘ U.val.map len =
    (len qa + len qb) ::ₘ ((len qa ::ₘ len qb ::ₘ U.val.map len).erase (len qa)).erase (len qb)
  rw [Multiset.erase_cons_head, Multiset.erase_cons_head]

end Equiv.Perm

/-! ### Part (2): Induced and explicit part-level join--cut systems on partitions -/

namespace Nat.Partition

/-- **Induced formal power-series join--cut system on `(n + 1).Partition`.** -/
theorem monotoneWalkPowerSeries_sub_X_mul_sum_rep (R : Type*) [CommRing R] {n : ℕ}
    (rep : (n + 1).Partition → Equiv.Perm (Fin (n + 1)))
    (hrep : ∀ α, (rep α).finPartition' = α) (α : (n + 1).Partition) :
    α.monotoneWalkPowerSeries R - PowerSeries.X * ∑ i : Fin n,
        ((rep α * Equiv.swap i.castSucc (Fin.last n)).finPartition').monotoneWalkPowerSeries R =
      if h : rep α (Fin.last n) = Fin.last n then
        ((Equiv.Perm.restrictPerm (rep α) h).finPartition').monotoneWalkPowerSeries R else 0 := by
  have h := Equiv.Perm.monotoneWalkPowerSeries_sub_X_mul_sum R (rep α)
  simpa only [← Equiv.Perm.monotoneWalkPowerSeries_finPartition, hrep α] using h

/-- **Induced analytic join--cut system on `(n + 1).Partition`** (`|x| * (n : ℝ) < 1`). -/
theorem monotoneWalkSeries_sub_mul_sum_rep {n : ℕ}
    (rep : (n + 1).Partition → Equiv.Perm (Fin (n + 1)))
    (hrep : ∀ α, (rep α).finPartition' = α) (α : (n + 1).Partition) {x : ℝ}
    (hx : |x| * (n : ℝ) < 1) :
    α.monotoneWalkSeries x - x * ∑ i : Fin n,
        ((rep α * Equiv.swap i.castSucc (Fin.last n)).finPartition').monotoneWalkSeries x =
      if h : rep α (Fin.last n) = Fin.last n then
        ((Equiv.Perm.restrictPerm (rep α) h).finPartition').monotoneWalkSeries x else 0 := by
  have h := Equiv.Perm.monotoneWalkSeries_sub_mul_sum (rep α) hx
  simpa only [← Equiv.Perm.monotoneWalkSeries_finPartition, hrep α] using h

/-- **Induced analytic join--cut system on `d.Partition` (`1 ≤ d`)** (`|x| * ((d : ℝ) - 1) < 1`). -/
theorem monotoneWalkSeries_pred_sub_mul_sum_rep {d : ℕ} (hd : 1 ≤ d)
    (rep : d.Partition → Equiv.Perm (Fin d))
    (hrep : ∀ α, (rep α).finPartition' = α) (α : d.Partition) {x : ℝ}
    (hx : |x| * ((d : ℝ) - 1) < 1) :
    α.monotoneWalkSeries x - x * ∑ i : Fin (d - 1),
        ((rep α * Equiv.swap (⟨i.val, by omega⟩ : Fin d)
          ⟨d - 1, by omega⟩).finPartition').monotoneWalkSeries x =
      if h : rep α ⟨d - 1, by omega⟩ = ⟨d - 1, by omega⟩ then
        ((Equiv.Perm.restrictPermPred hd (rep α) h).finPartition').monotoneWalkSeries x else 0 := by
  have h := Equiv.Perm.monotoneWalkSeries_pred_sub_mul_sum hd (rep α) hx
  simpa only [← Equiv.Perm.monotoneWalkSeries_finPartition, hrep α] using h

/-- Cycle-join operation on `α : d.Partition`: merges `c₀` and `p` into `c₀ + p`. -/
def joinErase {d : ℕ} (α : d.Partition) {c₀ : ℕ} (hc₀ : c₀ ∈ α.parts) {p : ℕ}
    (hp : p ∈ α.parts.erase c₀) : d.Partition where
  parts := (c₀ + p) ::ₘ (α.parts.erase c₀).erase p
  parts_pos {q} hq := by
    rcases Multiset.mem_cons.mp hq with rfl | hq'
    · exact Nat.add_pos_left (α.parts_pos hc₀) p
    · exact α.parts_pos (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hq'))
  parts_sum := by
    have hs1 := congrArg Multiset.sum (Multiset.cons_erase hp)
    have hs2 := congrArg Multiset.sum (Multiset.cons_erase hc₀)
    rw [Multiset.sum_cons] at hs1 hs2 ⊢; rw [α.parts_sum] at hs2; omega

@[simp, grind =]
theorem parts_joinErase {d : ℕ} (α : d.Partition) {c₀ : ℕ} (hc₀ : c₀ ∈ α.parts) {p : ℕ}
    (hp : p ∈ α.parts.erase c₀) :
    (α.joinErase hc₀ hp).parts = (c₀ + p) ::ₘ (α.parts.erase c₀).erase p := by rfl

/-- Cycle join decreases the number of parts of `α` by `1`. -/
@[grind =]
theorem card_parts_joinErase {d : ℕ} (α : d.Partition) {c₀ : ℕ} (hc₀ : c₀ ∈ α.parts) {p : ℕ}
    (hp : p ∈ α.parts.erase c₀) : (α.joinErase hc₀ hp).parts.card + 1 = α.parts.card := by
  have h1 := congrArg Multiset.card (Multiset.cons_erase hp)
  have h2 := congrArg Multiset.card (Multiset.cons_erase hc₀)
  simp only [parts_joinErase, Multiset.card_cons] at h1 h2 ⊢; omega

/-- Cycle-cut operation on `α : d.Partition`: splits `c₀` into `s` and `c₀ - s` (`1 ≤ s < c₀`). -/
def cutErase {d : ℕ} (α : d.Partition) {c₀ : ℕ} (hc₀ : c₀ ∈ α.parts) {s : ℕ}
    (hs₁ : 1 ≤ s) (hs₂ : s < c₀) : d.Partition where
  parts := s ::ₘ (c₀ - s) ::ₘ α.parts.erase c₀
  parts_pos {q} hq := by
    rcases Multiset.mem_cons.mp hq with rfl | hq'; · omega
    rcases Multiset.mem_cons.mp hq' with rfl | hq''; · omega
    exact α.parts_pos (Multiset.mem_of_mem_erase hq'')
  parts_sum := by
    have h2 := congrArg Multiset.sum (Multiset.cons_erase hc₀)
    rw [Multiset.sum_cons, α.parts_sum] at h2; rw [Multiset.sum_cons, Multiset.sum_cons]; omega

@[simp, grind =]
theorem parts_cutErase {d : ℕ} (α : d.Partition) {c₀ : ℕ} (hc₀ : c₀ ∈ α.parts) {s : ℕ}
    (hs₁ : 1 ≤ s) (hs₂ : s < c₀) :
    (α.cutErase hc₀ hs₁ hs₂).parts = s ::ₘ (c₀ - s) ::ₘ α.parts.erase c₀ := by rfl

/-- Cycle cut increases the number of parts of `α` by `1`. -/
@[grind =]
theorem card_parts_cutErase {d : ℕ} (α : d.Partition) {c₀ : ℕ} (hc₀ : c₀ ∈ α.parts) {s : ℕ}
    (hs₁ : 1 ≤ s) (hs₂ : s < c₀) : (α.cutErase hc₀ hs₁ hs₂).parts.card = α.parts.card + 1 := by
  have h2 := congrArg Multiset.card (Multiset.cons_erase hc₀)
  simp only [parts_cutErase, Multiset.card_cons] at h2 ⊢; omega

/-- Point-stabilizer part removal: given `1 ∈ α.parts` on `(n + 1).Partition`, erases one `1`. -/
def eraseOne {n : ℕ} (α : (n + 1).Partition) (h1 : 1 ∈ α.parts) : n.Partition where
  parts := α.parts.erase 1
  parts_pos {_} hq := α.parts_pos (Multiset.mem_of_mem_erase hq)
  parts_sum := by
    have hs := congrArg Multiset.sum (Multiset.cons_erase h1)
    rw [Multiset.sum_cons, α.parts_sum] at hs; omega

@[simp, grind =]
theorem parts_eraseOne {n : ℕ} (α : (n + 1).Partition) (h1 : 1 ∈ α.parts) :
    (α.eraseOne h1).parts = α.parts.erase 1 := by rfl

private lemma le_succ_of_mem_parts {n : ℕ} {α : (n + 1).Partition} {c₀ : ℕ} (hc₀ : c₀ ∈ α.parts) :
    1 ≤ c₀ ∧ c₀ ≤ n + 1 ∧ (α.parts.erase c₀).sum = n + 1 - c₀ := by
  have h1 : 1 ≤ c₀ := α.parts_pos hc₀
  have hs := congrArg Multiset.sum (Multiset.cons_erase hc₀)
  rw [Multiset.sum_cons, α.parts_sum] at hs; exact ⟨h1, by omega, by omega⟩

private noncomputable def tailLeftPerm {n : ℕ} (α : (n + 1).Partition) {c₀ : ℕ}
    (hc₀ : c₀ ∈ α.parts) : Equiv.Perm (Fin (n + 1 - c₀)) :=
  Classical.choose <| exists_perm_partition_eq
    ⟨α.parts.erase c₀, fun {_} hp ↦ α.parts_pos (Multiset.mem_of_mem_erase hp),
      (le_succ_of_mem_parts hc₀).2.2⟩

private lemma parts_tailLeftPerm {n : ℕ} (α : (n + 1).Partition) {c₀ : ℕ} (hc₀ : c₀ ∈ α.parts) :
    (α.tailLeftPerm hc₀).partition.parts = α.parts.erase c₀ :=
  Classical.choose_spec <| exists_perm_partition_eq
    ⟨α.parts.erase c₀, fun {_} hp ↦ α.parts_pos (Multiset.mem_of_mem_erase hp),
      (le_succ_of_mem_parts hc₀).2.2⟩

/-- Representative permutation in `Equiv.Perm (Fin (n + 1))` of cycle type `α : (n + 1).Partition`
whose cycle on `[n + 1 - c₀, n]` is `Equiv.Perm.contiguousCycle (n + 1 - c₀) c₀ _`. -/
noncomputable def tailContiguousRep {n : ℕ} (α : (n + 1).Partition) {c₀ : ℕ}
    (hc₀ : c₀ ∈ α.parts) : Equiv.Perm (Fin (n + 1)) :=
  (finCongr (by have := (le_succ_of_mem_parts hc₀).2.1; omega)).permCongr
    (Equiv.Perm.finSumPerm (α.tailLeftPerm hc₀) (finRotate c₀))

private lemma finRotate_parts_singleton {c : ℕ} (hc : 1 ≤ c) :
    (finRotate c).partition.parts = {c} := by
  have horb : TauCeti.orbitCount (finRotate c) = 1 := by
    rw [← Equiv.Perm.contiguousCycle_zero_self,
      Equiv.Perm.orbitCount_contiguousCycle (by omega) hc]; omega
  rw [Equiv.Perm.orbitCount_eq_card_parts_partition, Multiset.card_eq_one] at horb
  obtain ⟨q, hq⟩ := horb; have hsum := (finRotate c).partition.parts_sum
  rw [hq, Multiset.sum_singleton, Fintype.card_fin] at hsum; rw [hq, hsum]

@[simp, grind =]
theorem finPartition_tailContiguousRep {n : ℕ} (α : (n + 1).Partition) {c₀ : ℕ}
    (hc₀ : c₀ ∈ α.parts) : (α.tailContiguousRep hc₀).finPartition' = α := by
  rw [Equiv.Perm.finPartition_eq_iff_parts_eq, tailContiguousRep,
    Equiv.Perm.parts_partition_permCongr, Equiv.Perm.parts_partition_finSumPerm,
    α.parts_tailLeftPerm hc₀, finRotate_parts_singleton (le_succ_of_mem_parts hc₀).1, add_comm,
    Multiset.singleton_add, Multiset.cons_erase hc₀]

/-- On `[n + 1 - c₀, n]`, `α.tailContiguousRep hc₀` agrees with
`Equiv.Perm.contiguousCycle (n + 1 - c₀) c₀ _`. -/
theorem tailContiguousRep_apply_of_ge {n : ℕ} (α : (n + 1).Partition) {c₀ : ℕ}
    (hc₀ : c₀ ∈ α.parts) {x : Fin (n + 1)} (hx : n + 1 - c₀ ≤ x.val) :
    α.tailContiguousRep hc₀ x = Equiv.Perm.contiguousCycle' (n + 1 - c₀) c₀
      (by have := (le_succ_of_mem_parts hc₀).2.1; omega) x := by
  have hb := le_succ_of_mem_parts hc₀; let m := n + 1 - c₀
  have hmc : m + c₀ = n + 1 := by dsimp [m]; have := hb.2.1; omega
  let j : Fin c₀ := ⟨x.val - m, by have := x.isLt; dsimp [m] at hx ⊢; omega⟩
  have hsymm : (finCongr hmc).symm x = Fin.natAdd m j := Fin.ext (by dsimp [j, m]; omega)
  rw [tailContiguousRep, Equiv.permCongr_apply, hsymm, Equiv.Perm.finSumPerm_apply_natAdd]
  ext; rw [Equiv.Perm.val_contiguousCycle]; have := x.isLt
  simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.coe_finRotate_eq_ite, j]
  split_ifs <;> dsimp [m] at * <;> omega

@[simp, grind =]
theorem tailContiguousRep_apply_last_iff {n : ℕ} (α : (n + 1).Partition) {c₀ : ℕ}
    (hc₀ : c₀ ∈ α.parts) :
    α.tailContiguousRep hc₀ (Fin.last n) = Fin.last n ↔ c₀ = 1 := by
  have hb := le_succ_of_mem_parts hc₀
  rw [α.tailContiguousRep_apply_of_ge hc₀ (by simp; omega), Fin.ext_iff,
    Equiv.Perm.val_contiguousCycle]; simp only [Fin.val_last]; split_ifs <;> omega

@[simp, grind =]
theorem finPartition_restrictPerm_tailContiguousRep {n : ℕ} (α : (n + 1).Partition) {c₀ : ℕ}
    (hc₀ : c₀ ∈ α.parts) (h : α.tailContiguousRep hc₀ (Fin.last n) = Fin.last n) :
    (Equiv.Perm.restrictPerm (α.tailContiguousRep hc₀) h).finPartition' =
      α.eraseOne ((α.tailContiguousRep_apply_last_iff hc₀).mp h ▸ hc₀) := by
  rw [Equiv.Perm.finPartition_eq_iff_parts_eq, Equiv.Perm.parts_partition_restrictPerm,
    parts_eraseOne, ← Equiv.Perm.parts_finPartition', finPartition_tailContiguousRep]

/-- Weighted sum of `f : d.Partition → R` across the `d - 1` join/cut neighbors of `(α, c₀)`. -/
def joinCutNeighborSum {R : Type*} [Semiring R] {d : ℕ} (f : d.Partition → R)
    (α : d.Partition) {c₀ : ℕ} (hc₀ : c₀ ∈ α.parts) : R :=
  (((α.parts.erase c₀).attach.map fun ⟨p, hp⟩ ↦ (p : R) * f (α.joinErase hc₀ hp)).sum) +
    ∑ k : Fin (c₀ - 1), f (α.cutErase hc₀ (Nat.succ_pos k.val) (by have := k.isLt; omega))

/-- Explicit definition of `Nat.Partition.joinCutNeighborSum`. -/
theorem joinCutNeighborSum_def {R : Type*} [Semiring R] {d : ℕ} (f : d.Partition → R)
    (α : d.Partition) {c₀ : ℕ} (hc₀ : c₀ ∈ α.parts) :
    α.joinCutNeighborSum f hc₀ =
      (((α.parts.erase c₀).attach.map fun ⟨p, hp⟩ ↦ (p : R) * f (α.joinErase hc₀ hp)).sum) +
        ∑ k : Fin (c₀ - 1),
          f (α.cutErase hc₀ (Nat.succ_pos k.val) (by have := k.isLt; omega)) := by rfl

/-- Rewriting the cut sum in `Nat.Partition.joinCutNeighborSum` over `s ∈ Finset.Ico 1 c₀`. -/
theorem joinCutNeighborSum_eq_sum_Ico {R : Type*} [Semiring R] {d : ℕ} (f : d.Partition → R)
    (α : d.Partition) {c₀ : ℕ} (hc₀ : c₀ ∈ α.parts) :
    α.joinCutNeighborSum f hc₀ =
      (((α.parts.erase c₀).attach.map fun ⟨p, hp⟩ ↦ (p : R) * f (α.joinErase hc₀ hp)).sum) +
        ∑ s : ↥(Finset.Ico 1 c₀),
          f (α.cutErase hc₀ (Finset.mem_Ico.mp s.property).1 (Finset.mem_Ico.mp s.property).2) := by
  rw [joinCutNeighborSum_def]; congr 1; have := α.parts_pos hc₀
  let e : Fin (c₀ - 1) ≃ ↥(Finset.Ico 1 c₀) :=
    { toFun := fun k ↦ ⟨k.val + 1, Finset.mem_Ico.mpr ⟨Nat.succ_pos k.val, by omega⟩⟩
      invFun := fun s ↦ ⟨s.val - 1, by have := Finset.mem_Ico.mp s.property; omega⟩
      left_inv := fun k ↦ Fin.ext (by dsimp only; omega)
      right_inv := fun s ↦ Subtype.ext (by have :=
          (Finset.mem_Ico.mp s.property).1; dsimp only; omega) }
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Explicit list-indexed formula for `Nat.Partition.joinCutNeighborSum` whenever
`α.parts = ↑(c₀ :: rest)` (in particular when `c₀ :: rest = α.parts.sort (· ≤ ·)`). -/
theorem joinCutNeighborSum_of_parts_eq_coe_cons {R : Type*} [Semiring R] {d : ℕ}
    (f : d.Partition → R) (α : d.Partition) {c₀ : ℕ} {rest : List ℕ}
    (hparts : α.parts = ↑(c₀ :: rest)) :
    let hc₀ : c₀ ∈ α.parts := hparts ▸ Multiset.mem_coe.mpr List.mem_cons_self
    α.joinCutNeighborSum f hc₀ =
      (∑ j : Fin rest.length, ((List.get rest j : ℕ) : R) *
        f (α.joinErase (p := List.get rest j) hc₀ (by
          rw [hparts, ← Multiset.cons_coe, Multiset.erase_cons_head]
          exact Multiset.mem_coe.mpr (List.get_mem rest j)))) +
        ∑ k : Fin (c₀ - 1),
          f (α.cutErase hc₀ (Nat.succ_pos k.val) (by have := k.isLt; omega)) := by
  intro hc₀; rw [joinCutNeighborSum_def]; congr 1
  have herase : α.parts.erase c₀ = ↑rest := by
    rw [hparts, ← Multiset.cons_coe, Multiset.erase_cons_head]
  let G : ℕ → R := fun p ↦ if hp : p ∈ α.parts.erase c₀ then (p : R) * f (α.joinErase hc₀ hp) else 0
  have hlhs : ((α.parts.erase c₀).attach.map fun ⟨p, hp⟩ ↦ (p : R) * f (α.joinErase hc₀ hp)) =
      (α.parts.erase c₀).map G := by
    rw [← Multiset.attach_map_val' (α.parts.erase c₀) G]
    exact Multiset.map_congr rfl fun ⟨p, hp⟩ _ ↦ by dsimp only [G]; rw [dite_eq_left hp]
  have hofFn : rest.map G = List.ofFn fun j : Fin rest.length ↦ G (List.get rest j) :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [hlhs, herase, Multiset.map_coe, Multiset.sum_coe, hofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : List.get rest j ∈ α.parts.erase c₀ :=
    herase ▸ Multiset.mem_coe.mpr (List.get_mem rest j)
  exact dite_eq_left hj

private lemma contiguousCycle_cut_parts {c' k : ℕ} (hk : k < c') :
    (Equiv.Perm.contiguousCycle' 0 (k + 1) (by omega) *
      Equiv.Perm.contiguousCycle' (k + 1) (c' - k)
        (by omega : (k + 1) + (c' - k) ≤ c' + 1)).partition.parts = {k + 1, c' + 1 - (k + 1)} := by
  let e : Fin ((k + 1) + (c' - k)) ≃ Fin (c' + 1) := finCongr (by omega)
  have heq : Equiv.Perm.contiguousCycle' 0 (k + 1) (by omega) *
        Equiv.Perm.contiguousCycle' (k + 1) (c' - k) (by omega) =
      e.permCongr (Equiv.Perm.finSumPerm (finRotate (k + 1)) (finRotate (c' - k))) := by
    ext x; have hlt := x.isLt
    by_cases hx : x.val < k + 1
    · have he : e.symm x = Fin.castAdd (c' - k) ⟨x.val, hx⟩ := Fin.ext (by simp [e])
      rw [Equiv.permCongr_apply, he, Equiv.Perm.finSumPerm_apply_castAdd, Equiv.Perm.mul_apply,
        Equiv.Perm.val_contiguousCycle, Equiv.Perm.val_contiguousCycle]
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.coe_finRotate_eq_ite]
      split_ifs <;> omega
    · have he : e.symm x = Fin.natAdd (k + 1) ⟨x.val - (k + 1), by omega⟩ :=
        Fin.ext (by dsimp [e]; omega)
      rw [Equiv.permCongr_apply, he, Equiv.Perm.finSumPerm_apply_natAdd, Equiv.Perm.mul_apply,
        Equiv.Perm.val_contiguousCycle, Equiv.Perm.val_contiguousCycle]
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.coe_finRotate_eq_ite]
      split_ifs <;> omega
  rw [heq, Equiv.Perm.parts_partition_permCongr, Equiv.Perm.parts_partition_finSumPerm,
    finRotate_parts_singleton (Nat.succ_pos k), finRotate_parts_singleton (by omega),
    show c' - k = c' + 1 - (k + 1) by omega, Multiset.singleton_add]; rfl

/-- Inside `[n + 1 - c₀, n - 1]`, right-multiplying `α.tailContiguousRep hc₀` by
`Equiv.swap i.castSucc (Fin.last n)` cuts `c₀` into `s := i.val - (n + 1 - c₀) + 1` and `c₀ - s`. -/
theorem finPartition_tailContiguousRep_mul_swap_of_ge {n : ℕ} (α : (n + 1).Partition) {c₀ : ℕ}
    (hc₀ : c₀ ∈ α.parts) {i : Fin n} (hi : n + 1 - c₀ ≤ i.val) :
    (α.tailContiguousRep hc₀ * Equiv.swap i.castSucc (Fin.last n)).finPartition' =
      α.cutErase hc₀ (Nat.succ_pos (i.val - (n + 1 - c₀))) (by have := i.isLt; omega) := by
  have hb := le_succ_of_mem_parts hc₀; let m := n + 1 - c₀
  have hc2 : 2 ≤ c₀ := by have := i.isLt; omega
  obtain ⟨c', rfl⟩ : ∃ c', c₀ = c' + 1 := ⟨c₀ - 1, by omega⟩
  let k : ℕ := i.val - m; have hk : k < c' := by have := i.isLt; omega
  let e : Fin (m + (c' + 1)) ≃ Fin (n + 1) := finCongr (by dsimp [m]; have := hb.2.1; omega)
  have hsw : Equiv.swap i.castSucc (Fin.last n) =
      e.permCongr (Equiv.Perm.finSumPerm (1 : Equiv.Perm (Fin m))
        (Equiv.swap (⟨k, by omega⟩ : Fin (c' + 1)) ⟨c', by omega⟩)) := by
    have h1 : Equiv.Perm.finSumPerm (1 : Equiv.Perm (Fin m))
        (Equiv.swap (⟨k, by omega⟩ : Fin (c' + 1)) ⟨c', by omega⟩) =
        Equiv.swap (Fin.natAdd m ⟨k, by omega⟩) (Fin.natAdd m ⟨c', by omega⟩) := by
      ext x; induction x using Fin.addCases with
      | left _ =>
        rw [Equiv.Perm.finSumPerm_apply_castAdd, Equiv.Perm.one_apply, Equiv.swap_apply_of_ne_of_ne
          (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))]
      | right v =>
        rw [Equiv.Perm.finSumPerm_apply_natAdd]
        rcases eq_or_ne v ⟨k, by omega⟩ with rfl | hvk; · simp
        rcases eq_or_ne v ⟨c', by omega⟩ with rfl | hvc; · simp
        rw [Equiv.swap_apply_of_ne_of_ne hvk hvc, Equiv.swap_apply_of_ne_of_ne
          ((Fin.natAdd_injective _ m).ne hvk) ((Fin.natAdd_injective _ m).ne hvc)]
    rw [h1, permCongr_swap_eq,
      show e (Fin.natAdd m ⟨k, by omega⟩) = i.castSucc from Fin.ext (by dsimp [e, k, m]; omega),
      show e (Fin.natAdd m ⟨c', by omega⟩) = Fin.last n from Fin.ext (by dsimp [e, m]; omega)]
  rw [Equiv.Perm.finPartition_eq_iff_parts_eq, tailContiguousRep, hsw,
    ← Equiv.permCongrHom_coe, ← map_mul, Equiv.permCongrHom_coe,
    Equiv.Perm.parts_partition_permCongr, Equiv.Perm.finSumPerm_mul, mul_one,
    Equiv.Perm.parts_partition_finSumPerm, α.parts_tailLeftPerm hc₀,
    Equiv.Perm.finRotate_mul_swap_last hk, contiguousCycle_cut_parts hk, parts_cutErase]
  change α.parts.erase (c' + 1) + {k + 1, c' + 1 - (k + 1)} =
    (k + 1) ::ₘ (c' + 1 - (k + 1)) ::ₘ α.parts.erase (c' + 1)
  rw [add_comm, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]

private lemma sum_univ_apply_minimalPeriod_plain {M : Type*} [AddCommMonoid M] {m : ℕ}
    (τ : Equiv.Perm (Fin m)) (G : ℕ → M) :
    (∀ u : Fin m, Function.minimalPeriod τ u ∈ τ.partition.parts) ∧
      ∑ u : Fin m, G (Function.minimalPeriod τ u) =
        (τ.partition.parts.map fun p ↦ p • G p).sum := by
  let Q := Quotient (Equiv.Perm.SameCycle.setoid τ)
  let _ : DecidableEq Q := Classical.decEq Q; let _ : Fintype Q := Fintype.ofFinite Q
  let qOf : Fin m → Q := Quotient.mk (Equiv.Perm.SameCycle.setoid τ)
  let len : Q → ℕ := Quotient.lift (Function.minimalPeriod τ) fun _ _ h ↦ h.minimalPeriod_eq
  have hparts : τ.partition.parts = (Finset.univ : Finset Q).val.map len := by
    rw [← Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_eq_map_univ τ (Equiv.refl Q)
      (f := len) (fun _ ↦ rfl)]
  refine ⟨fun u ↦ by rw [hparts]; exact Multiset.mem_map_of_mem len (Finset.mem_univ (qOf u)), ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := qOf) (fun _ _ ↦ Finset.mem_univ _)]
  have hfib_sum : ∀ q : Q, (∑ u ∈ Finset.univ.filter (fun x ↦ qOf x = q),
      G (Function.minimalPeriod τ u)) = len q • G (len q) := fun q ↦ by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    have hset : (Finset.univ.filter fun x ↦ qOf x = qOf z) =
        Finset.univ.filter (τ.SameCycle · z) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, qOf]
      exact Quotient.eq (r := Equiv.Perm.SameCycle.setoid τ)
    have hcard : (Finset.univ.filter fun x ↦ qOf x = qOf z).card = len (qOf z) := by
      rw [hset, ← Set.ncard_coe_finset, show (↑(Finset.univ.filter (τ.SameCycle · z)) :
        Set (Fin m)) = {x | τ.SameCycle z x} from by
          ext x; exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))).trans
            ⟨Equiv.Perm.SameCycle.symm, Equiv.Perm.SameCycle.symm⟩,
        Equiv.Perm.ncard_setOf_sameCycle]; rfl
    have hcongr : ∀ u ∈ Finset.univ.filter (fun x ↦ qOf x = qOf z),
        G (Function.minimalPeriod τ u) = G (len (qOf z)) := fun u hu ↦ by
      have hsc : τ.SameCycle u z :=
        (Quotient.eq (r := Equiv.Perm.SameCycle.setoid τ)).mp (Finset.mem_filter.mp hu).2
      exact congrArg G hsc.minimalPeriod_eq
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard]
  rw [Finset.sum_congr rfl fun q _ ↦ hfib_sum q, hparts, Multiset.map_map,
    Finset.sum_eq_multiset_sum]; rfl

/-- **Explicit neighbor-sum identity for `Nat.Partition.tailContiguousRep`:** summing `f` over
`(α.tailContiguousRep hc₀ * (i n)).finPartition` equals `α.joinCutNeighborSum f hc₀`. -/
theorem sum_tailContiguousRep_mul_swap_eq_joinCutNeighborSum {R : Type*} [Semiring R] {n : ℕ}
    (f : (n + 1).Partition → R) (α : (n + 1).Partition) {c₀ : ℕ} (hc₀ : c₀ ∈ α.parts) :
    (∑ i : Fin n,
        f ((α.tailContiguousRep hc₀ * Equiv.swap i.castSucc (Fin.last n)).finPartition')) =
      α.joinCutNeighborSum f hc₀ := by
  classical
  have hb := le_succ_of_mem_parts hc₀; let m := n + 1 - c₀
  have hmc : m + c₀ = n + 1 := by dsimp [m]; have := hb.2.1; omega
  have hmn : m ≤ n := by dsimp [m]; have := hb.1; omega
  let S_lt : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < m
  let S_ge : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ m ≤ i.val
  have huniv : (Finset.univ : Finset (Fin n)) = S_lt ∪ S_ge := by
    ext i; simp only [S_lt, S_ge, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
    exact iff_of_true trivial (lt_or_ge i.val m)
  rw [huniv, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le_of_gt h1 h2),
    joinCutNeighborSum_def]
  congr 1
  · let τ := α.tailLeftPerm hc₀
    have hτ : τ.partition.parts = α.parts.erase c₀ := α.parts_tailLeftPerm hc₀
    let e : Fin (m + c₀) ≃ Fin (n + 1) := finCongr hmc
    let eLeft : Fin m ≃ ↥S_lt :=
      { toFun := fun u ↦ ⟨⟨u.val, lt_of_lt_of_le u.isLt hmn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩⟩
        invFun := fun i ↦ ⟨i.val.val, (Finset.mem_filter.mp i.property).2⟩
        left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
    let G : ℕ → R := fun p ↦ if hp : p ∈ α.parts.erase c₀ then f (α.joinErase hc₀ hp) else 0
    obtain ⟨hmem, hsum_orb⟩ := sum_univ_apply_minimalPeriod_plain τ G
    rw [← Finset.sum_coe_sort S_lt, ← eLeft.sum_comp]
    have hterm_lt : ∀ u : Fin m,
        f ((α.tailContiguousRep hc₀ *
            Equiv.swap (eLeft u).val.castSucc (Fin.last n)).finPartition') =
          G (Function.minimalPeriod τ u) := fun u ↦ by
      let p₀ := Function.minimalPeriod τ u
      have hp₀ : p₀ ∈ α.parts.erase c₀ := hτ ▸ hmem u
      change _ = G p₀; rw [show G p₀ = f (α.joinErase hc₀ hp₀) from dite_eq_left hp₀]; congr 1
      let a₀ : Fin (m + c₀) := Fin.castAdd c₀ u
      let v₀ : Fin c₀ := ⟨c₀ - 1, by have := hb.1; omega⟩
      let b₀ : Fin (m + c₀) := Fin.natAdd m v₀
      have hsw : Equiv.swap (eLeft u).val.castSucc (Fin.last n) =
          e.permCongr (Equiv.swap a₀ b₀) := by
        rw [permCongr_swap_eq]
        exact congrArg₂ Equiv.swap (Fin.ext rfl) (Fin.ext (by dsimp [e, b₀, v₀, m]; omega))
      have hnot_sc := Equiv.Perm.not_sameCycle_finSumPerm_castAdd_natAdd τ (finRotate c₀) u v₀
      have hper_a : Function.minimalPeriod (Equiv.Perm.finSumPerm τ (finRotate c₀)) a₀ = p₀ :=
        Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun k ↦ by
          simp [a₀, Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow,
            (Fin.castAdd_injective m c₀).eq_iff]
      have hper_b : Function.minimalPeriod (Equiv.Perm.finSumPerm τ (finRotate c₀)) b₀ = c₀ := by
        refine ((Function.minimalPeriod_eq_minimalPeriod_iff (g := finRotate c₀) (y := v₀)).mpr
          fun k ↦ by
            dsimp only [b₀, m]
            simp [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow,
              (Fin.natAdd_injective c₀ (n + 1 - c₀)).eq_iff]).trans ?_
        have horb : TauCeti.orbitCount (finRotate c₀) ≤ 1 := by
          rw [Equiv.Perm.orbitCount_eq_card_parts_partition,
            finRotate_parts_singleton hb.1, Multiset.card_singleton]
        rw [Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle _
          ((TauCeti.orbitCount_le_one_iff.mp horb) v₀) v₀, Nat.card_fin]
      rw [Equiv.Perm.finPartition_eq_iff_parts_eq, tailContiguousRep, hsw,
        ← Equiv.permCongrHom_coe, ← map_mul, Equiv.permCongrHom_coe,
        Equiv.Perm.parts_partition_permCongr,
        Equiv.Perm.parts_partition_mul_swap_of_not_sameCycle hnot_sc, hper_a, hper_b,
        Equiv.Perm.parts_partition_finSumPerm, α.parts_tailLeftPerm hc₀,
        finRotate_parts_singleton hb.1, parts_joinErase,
        add_comm (α.parts.erase c₀) {c₀}, Multiset.singleton_add, add_comm p₀ c₀]
      congr 1; rw [Multiset.erase_comm, Multiset.erase_cons_head]
    have hattach : (α.parts.erase c₀).map (fun p ↦ p • G p) =
        (α.parts.erase c₀).attach.map (fun x ↦ x.val • G x.val) :=
      (Multiset.attach_map_val' (α.parts.erase c₀) (fun p ↦ p • G p)).symm
    rw [Finset.sum_congr rfl fun u _ ↦ hterm_lt u, hsum_orb, hτ, hattach]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun ⟨p, hp⟩ _ ↦ by
      simp [G, dite_eq_left hp, nsmul_eq_mul])
  · let eRight : Fin (c₀ - 1) ≃ ↥S_ge :=
      { toFun := fun k ↦ ⟨⟨m + k.val, by have := k.isLt; dsimp [m]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
        invFun := fun i ↦ ⟨i.val.val - m, by
          have := (Finset.mem_filter.mp i.property).2; have := i.val.isLt; dsimp [m] at *; omega⟩
        left_inv := fun k ↦ Fin.ext (by dsimp only; omega)
        right_inv := fun i ↦ Subtype.ext (Fin.ext (by
          have := (Finset.mem_filter.mp i.property).2; dsimp only; omega)) }
    rw [← Finset.sum_coe_sort S_ge, ← eRight.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [α.finPartition_tailContiguousRep_mul_swap_of_ge hc₀ (Finset.mem_filter.mp
        (eRight k).property).2]
    congr 2; dsimp [eRight]; omega

/-- **Explicit part-level walk-count recurrence** for `α : (n + 1).Partition` and `c₀ ∈ α.parts`. -/
theorem monotoneWalkCount_succ_eq_joinCutNeighborSum {n : ℕ} (α : (n + 1).Partition) {c₀ : ℕ}
    (hc₀ : c₀ ∈ α.parts) (r : ℕ) :
    α.monotoneWalkCount (r + 1) =
      (if h1 : c₀ = 1 then (α.eraseOne (h1 ▸ hc₀)).monotoneWalkCount (r + 1) else 0) +
        α.joinCutNeighborSum (fun β ↦ β.monotoneWalkCount r) hc₀ := by
  have hrec := Equiv.Perm.monotoneWalkCount_succ_one_eq r (α.tailContiguousRep hc₀)
  simp only [← Equiv.Perm.monotoneWalkCount_finPartition, α.finPartition_tailContiguousRep hc₀]
    at hrec
  rw [hrec, α.sum_tailContiguousRep_mul_swap_eq_joinCutNeighborSum
    (fun β ↦ β.monotoneWalkCount r) hc₀]; congr 1
  by_cases h1 : c₀ = 1
  · rw [dite_eq_left ((α.tailContiguousRep_apply_last_iff hc₀).mpr h1), dite_eq_left h1,
      α.finPartition_restrictPerm_tailContiguousRep]
  · rw [dite_eq_right (mt (α.tailContiguousRep_apply_last_iff hc₀).mp h1), dite_eq_right h1]

/-- **Explicit part-level join--cut equation in `PowerSeries R`** for `α : (n + 1).Partition`. -/
theorem monotoneWalkPowerSeries_sub_X_mul_joinCutNeighborSum (R : Type*) [CommRing R] {n : ℕ}
    (α : (n + 1).Partition) {c₀ : ℕ} (hc₀ : c₀ ∈ α.parts) :
    α.monotoneWalkPowerSeries R -
        PowerSeries.X * α.joinCutNeighborSum (fun β ↦ β.monotoneWalkPowerSeries R) hc₀ =
      if h1 : c₀ = 1 then (α.eraseOne (h1 ▸ hc₀)).monotoneWalkPowerSeries R else 0 := by
  have h := Equiv.Perm.monotoneWalkPowerSeries_sub_X_mul_sum R (α.tailContiguousRep hc₀)
  simp only [← Equiv.Perm.monotoneWalkPowerSeries_finPartition,
    α.finPartition_tailContiguousRep hc₀] at h
  rw [α.sum_tailContiguousRep_mul_swap_eq_joinCutNeighborSum
    (fun β ↦ β.monotoneWalkPowerSeries R) hc₀] at h; rw [h]
  by_cases h1 : c₀ = 1
  · rw [dite_eq_left ((α.tailContiguousRep_apply_last_iff hc₀).mpr h1), dite_eq_left h1,
      α.finPartition_restrictPerm_tailContiguousRep]
  · rw [dite_eq_right (mt (α.tailContiguousRep_apply_last_iff hc₀).mp h1), dite_eq_right h1]

/-- **Explicit part-level analytic join--cut equation on `(n + 1).Partition`** (`|x| * n < 1`). -/
theorem monotoneWalkSeries_sub_mul_joinCutNeighborSum {n : ℕ} (α : (n + 1).Partition) {c₀ : ℕ}
    (hc₀ : c₀ ∈ α.parts) {x : ℝ} (hx : |x| * (n : ℝ) < 1) :
    α.monotoneWalkSeries x - x * α.joinCutNeighborSum (fun β ↦ β.monotoneWalkSeries x) hc₀ =
      if h1 : c₀ = 1 then (α.eraseOne (h1 ▸ hc₀)).monotoneWalkSeries x else 0 := by
  have h := Equiv.Perm.monotoneWalkSeries_sub_mul_sum (α.tailContiguousRep hc₀) hx
  simp only [← Equiv.Perm.monotoneWalkSeries_finPartition,
    α.finPartition_tailContiguousRep hc₀] at h
  rw [α.sum_tailContiguousRep_mul_swap_eq_joinCutNeighborSum
    (fun β ↦ β.monotoneWalkSeries x) hc₀] at h; rw [h]
  by_cases h1 : c₀ = 1
  · rw [dite_eq_left ((α.tailContiguousRep_apply_last_iff hc₀).mpr h1), dite_eq_left h1,
      α.finPartition_restrictPerm_tailContiguousRep]
  · rw [dite_eq_right (mt (α.tailContiguousRep_apply_last_iff hc₀).mp h1), dite_eq_right h1]

/-- Expanded multiset/`Finset.Ico` form of the analytic part-level join--cut equation on
`(n + 1).Partition`. -/
theorem monotoneWalkSeries_sub_mul_join_cut_eq {n : ℕ} (α : (n + 1).Partition) {c₀ : ℕ}
    (hc₀ : c₀ ∈ α.parts) {x : ℝ} (hx : |x| * (n : ℝ) < 1) :
    α.monotoneWalkSeries x - x * ((((α.parts.erase c₀).attach.map fun ⟨p, hp⟩ ↦
        (p : ℝ) * (α.joinErase hc₀ hp).monotoneWalkSeries x).sum) +
      ∑ s : ↥(Finset.Ico 1 c₀),
        (α.cutErase hc₀ (Finset.mem_Ico.mp s.property).1
          (Finset.mem_Ico.mp s.property).2).monotoneWalkSeries x) =
      if h1 : c₀ = 1 then (α.eraseOne (h1 ▸ hc₀)).monotoneWalkSeries x else 0 := by
  rw [← α.joinCutNeighborSum_eq_sum_Ico (fun β ↦ β.monotoneWalkSeries x) hc₀]
  exact α.monotoneWalkSeries_sub_mul_joinCutNeighborSum hc₀ hx

end Nat.Partition

/-! ### Part (3): Strict $\ell^\infty$ diagonal-dominance uniqueness and rational certification -/

private lemma diagonal_dominant_ker_eq_zero_normed {ι κ 𝕜 : Type*} [Finite ι] [Fintype κ]
    [NormedField 𝕜] (step : ι → κ → ι) {x : 𝕜} (hx : ‖x‖ * (Fintype.card κ : ℝ) < 1) {h : ι → 𝕜}
    (hh : ∀ a : ι, h a - x * ∑ k : κ, h (step a k) = 0) : h = 0 := by
  classical
  have _ := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hempty | hne; · funext a; exact isEmptyElim a
  obtain ⟨a₀, -, ha₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset ι) (fun a ↦ ‖h a‖) Finset.univ_nonempty
  have hmax : ∀ a : ι, ‖h a‖ ≤ ‖h a₀‖ := fun a ↦ ha₀_max a (Finset.mem_univ a)
  have ha₀_eq : h a₀ = x * ∑ k : κ, h (step a₀ k) := sub_eq_zero.mp (hh a₀)
  have hbound : ‖h a₀‖ ≤ (‖x‖ * (Fintype.card κ : ℝ)) * ‖h a₀‖ := by
    calc ‖h a₀‖ = ‖x‖ * ‖∑ k : κ, h (step a₀ k)‖ := by rw [ha₀_eq, norm_mul]
      _ ≤ ‖x‖ * ∑ k : κ, ‖h (step a₀ k)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg x)
      _ ≤ ‖x‖ * ∑ _k : κ, ‖h a₀‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hmax (step a₀ k)) (norm_nonneg x)
      _ = (‖x‖ * (Fintype.card κ : ℝ)) * ‖h a₀‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hnorm0 : ‖h a₀‖ = 0 := by have := norm_nonneg (h a₀); nlinarith
  funext a; exact norm_le_zero_iff.mp ((hmax a).trans (le_of_eq hnorm0))

private lemma diagonal_dominant_existsUnique_normed {ι κ 𝕜 : Type*} [Finite ι] [Fintype κ]
    [NormedField 𝕜] (step : ι → κ → ι) {x : 𝕜} (hx : ‖x‖ * (Fintype.card κ : ℝ) < 1)
    (rhs : ι → 𝕜) : ∃! f : ι → 𝕜, ∀ a : ι, f a - x * ∑ k : κ, f (step a k) = rhs a := by
  classical
  have _ := Fintype.ofFinite ι
  let L : (ι → 𝕜) →ₗ[𝕜] (ι → 𝕜) :=
    { toFun := fun f a ↦ f a - x * ∑ k : κ, f (step a k)
      map_add' := fun f g ↦ funext fun a ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := fun c f ↦ funext fun a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro h hh
    exact diagonal_dominant_ker_eq_zero_normed step hx fun a ↦ congrFun hh a
  have hbij : Function.Bijective L := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨f, hf⟩ := hbij.2 rhs
  exact ⟨f, fun a ↦ congrFun hf a, fun g hg ↦ hbij.1 ((funext hg).trans hf.symm)⟩

private lemma diagonal_dominant_existsUnique_rat {ι κ : Type*} [Finite ι] [Fintype κ]
    (step : ι → κ → ι) {q : ℚ} (hq : |q| * (Fintype.card κ : ℚ) < 1) (rhs : ι → ℚ) :
    ∃! f : ι → ℚ, ∀ a : ι, f a - q * ∑ k : κ, f (step a k) = rhs a := by
  classical
  have _ := Fintype.ofFinite ι
  let L : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) :=
    { toFun := fun f a ↦ f a - q * ∑ k : κ, f (step a k)
      map_add' := fun f g ↦ funext fun a ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := fun c f ↦ funext fun a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring }
  have hqR : ‖(q : ℝ)‖ * (Fintype.card κ : ℝ) < 1 := by rw [Real.norm_eq_abs]; exact_mod_cast hq
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro h hh
    have hR : (fun a : ι ↦ (h a : ℝ)) = 0 :=
      diagonal_dominant_ker_eq_zero_normed step hqR fun a ↦ by
        have ha : L h a = 0 := congrFun hh a
        simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, Rat.cast_sub, Rat.cast_mul, Rat.cast_sum,
          Rat.cast_zero] using congrArg (Rat.cast : ℚ → ℝ) ha
    funext a; exact Rat.cast_injective ((congrFun hR a).trans Rat.cast_zero.symm)
  have hbij : Function.Bijective L := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨f, hf⟩ := hbij.2 rhs
  exact ⟨f, fun a ↦ congrFun hf a, fun g hg ↦ hbij.1 ((funext hg).trans hf.symm)⟩

namespace Equiv.Perm

/-- **Strict $\ell^\infty$ diagonal-dominance existence and uniqueness on $S_{n+1}$** over `𝕜`. -/
theorem existsUnique_join_cut_solution {𝕜 : Type*} [NormedField 𝕜] {n : ℕ} {x : 𝕜}
    (hx : ‖x‖ * (n : ℝ) < 1) (rhs : Equiv.Perm (Fin (n + 1)) → 𝕜) :
    ∃! f : Equiv.Perm (Fin (n + 1)) → 𝕜, ∀ σ : Equiv.Perm (Fin (n + 1)),
      f σ - x * ∑ i : Fin n, f (σ * Equiv.swap i.castSucc (Fin.last n)) = rhs σ :=
  diagonal_dominant_existsUnique_normed
    (fun σ (i : Fin n) ↦ σ * Equiv.swap i.castSucc (Fin.last n))
    (by simpa only [Fintype.card_fin] using hx) rhs

/-- **Uniqueness of solutions to the last-step join--cut system on $S_{n+1}$** over `𝕜`. -/
theorem eq_of_join_cut_eq {𝕜 : Type*} [NormedField 𝕜] {n : ℕ} {x : 𝕜}
    (hx : ‖x‖ * (n : ℝ) < 1) {f₁ f₂ : Equiv.Perm (Fin (n + 1)) → 𝕜}
    (h : ∀ σ : Equiv.Perm (Fin (n + 1)),
      f₁ σ - x * ∑ i : Fin n, f₁ (σ * Equiv.swap i.castSucc (Fin.last n)) =
        f₂ σ - x * ∑ i : Fin n, f₂ (σ * Equiv.swap i.castSucc (Fin.last n))) : f₁ = f₂ := by
  obtain ⟨_, -, huniq⟩ := existsUnique_join_cut_solution hx
    (fun σ ↦ f₂ σ - x * ∑ i : Fin n, f₂ (σ * Equiv.swap i.castSucc (Fin.last n)))
  exact (huniq f₁ h).trans (huniq f₂ fun _ ↦ rfl).symm

/-- **Strict $\ell^\infty$ diagonal-dominance existence and uniqueness on $S_d$ (`1 ≤ d`)** over
`𝕜` when `‖x‖ * ((d : ℝ) - 1) < 1`. -/
theorem existsUnique_join_cut_solution_pred {𝕜 : Type*} [NormedField 𝕜] {d : ℕ} (hd : 1 ≤ d)
    {x : 𝕜} (hx : ‖x‖ * ((d : ℝ) - 1) < 1) (rhs : Equiv.Perm (Fin d) → 𝕜) :
    ∃! f : Equiv.Perm (Fin d) → 𝕜, ∀ σ : Equiv.Perm (Fin d),
      f σ - x * ∑ i : Fin (d - 1),
        f (σ * Equiv.swap (⟨i.val, by omega⟩ : Fin d) ⟨d - 1, by omega⟩) = rhs σ :=
  diagonal_dominant_existsUnique_normed
    (fun σ (i : Fin (d - 1)) ↦ σ * Equiv.swap (⟨i.val, by omega⟩ : Fin d) ⟨d - 1, by omega⟩)
    (by simpa only [Fintype.card_fin, Nat.cast_sub hd, Nat.cast_one] using hx) rhs

/-- **Strict $\ell^\infty$ diagonal-dominance existence and uniqueness on $S_d$ (`1 ≤ d`) over
$\mathbb{Q}$** when `|q| * ((d : ℚ) - 1) < 1`. -/
theorem existsUnique_join_cut_rat_solution_pred {d : ℕ} (hd : 1 ≤ d) {q : ℚ}
    (hq : |q| * ((d : ℚ) - 1) < 1) (rhs : Equiv.Perm (Fin d) → ℚ) :
    ∃! f : Equiv.Perm (Fin d) → ℚ, ∀ σ : Equiv.Perm (Fin d),
      f σ - q * ∑ i : Fin (d - 1),
        f (σ * Equiv.swap (⟨i.val, by omega⟩ : Fin d) ⟨d - 1, by omega⟩) = rhs σ :=
  diagonal_dominant_existsUnique_rat
    (fun σ (i : Fin (d - 1)) ↦ σ * Equiv.swap (⟨i.val, by omega⟩ : Fin d) ⟨d - 1, by omega⟩)
    (by simpa only [Fintype.card_fin, Nat.cast_sub hd, Nat.cast_one] using hq) rhs

end Equiv.Perm

namespace Nat.Partition

/-- **Strict $\ell^\infty$ diagonal-dominance existence and uniqueness on `(n + 1).Partition`.** -/
theorem existsUnique_join_cut_rep_solution {𝕜 : Type*} [NormedField 𝕜] {n : ℕ}
    (rep : (n + 1).Partition → Equiv.Perm (Fin (n + 1))) {x : 𝕜}
    (hx : ‖x‖ * (n : ℝ) < 1) (rhs : (n + 1).Partition → 𝕜) :
    ∃! f : (n + 1).Partition → 𝕜, ∀ α : (n + 1).Partition,
      f α - x * ∑ i : Fin n,
        f ((rep α * Equiv.swap i.castSucc (Fin.last n)).finPartition') = rhs α :=
  diagonal_dominant_existsUnique_normed
    (fun α (i : Fin n) ↦ (rep α * Equiv.swap i.castSucc (Fin.last n)).finPartition')
    (by simpa only [Fintype.card_fin] using hx) rhs

/-- **Uniqueness of solutions to the representative join--cut system on `(n + 1).Partition`.** -/
theorem eq_of_join_cut_rep_eq {𝕜 : Type*} [NormedField 𝕜] {n : ℕ}
    (rep : (n + 1).Partition → Equiv.Perm (Fin (n + 1))) {x : 𝕜}
    (hx : ‖x‖ * (n : ℝ) < 1) {f₁ f₂ : (n + 1).Partition → 𝕜}
    (h : ∀ α : (n + 1).Partition,
      f₁ α - x * ∑ i : Fin n, f₁ ((rep α * Equiv.swap i.castSucc (Fin.last n)).finPartition') =
      f₂ α - x * ∑ i : Fin n, f₂ ((rep α * Equiv.swap i.castSucc (Fin.last n)).finPartition')) :
    f₁ = f₂ := by
  obtain ⟨_, -, huniq⟩ := existsUnique_join_cut_rep_solution rep hx fun α ↦
    f₂ α - x * ∑ i : Fin n, f₂ ((rep α * Equiv.swap i.castSucc (Fin.last n)).finPartition')
  exact (huniq f₁ h).trans (huniq f₂ fun _ ↦ rfl).symm

/-- **Strict $\ell^\infty$ diagonal-dominance existence and uniqueness on `d.Partition` (`1 ≤ d`)**
over `𝕜` when `‖x‖ * ((d : ℝ) - 1) < 1`. -/
theorem existsUnique_join_cut_rep_solution_pred {𝕜 : Type*} [NormedField 𝕜] {d : ℕ} (hd : 1 ≤ d)
    (rep : d.Partition → Equiv.Perm (Fin d)) {x : 𝕜}
    (hx : ‖x‖ * ((d : ℝ) - 1) < 1) (rhs : d.Partition → 𝕜) :
    ∃! f : d.Partition → 𝕜, ∀ α : d.Partition,
      f α - x * ∑ i : Fin (d - 1),
        f ((rep α * Equiv.swap (⟨i.val, by omega⟩ : Fin d)
          ⟨d - 1, by omega⟩).finPartition') = rhs α :=
  diagonal_dominant_existsUnique_normed
    (fun α (i : Fin (d - 1)) ↦
      (rep α * Equiv.swap (⟨i.val, by omega⟩ : Fin d) ⟨d - 1, by omega⟩).finPartition')
    (by simpa only [Fintype.card_fin, Nat.cast_sub hd, Nat.cast_one] using hx) rhs

/-- **Strict $\ell^\infty$ diagonal-dominance existence and uniqueness on `d.Partition` (`1 ≤ d`)
over $\mathbb{Q}$** when `|q| * ((d : ℚ) - 1) < 1`. -/
theorem existsUnique_join_cut_rat_solution_pred {d : ℕ} (hd : 1 ≤ d)
    (rep : d.Partition → Equiv.Perm (Fin d)) {q : ℚ}
    (hq : |q| * ((d : ℚ) - 1) < 1) (rhs : d.Partition → ℚ) :
    ∃! f : d.Partition → ℚ, ∀ α : d.Partition,
      f α - q * ∑ i : Fin (d - 1),
        f ((rep α * Equiv.swap (⟨i.val, by omega⟩ : Fin d)
          ⟨d - 1, by omega⟩).finPartition') = rhs α :=
  diagonal_dominant_existsUnique_rat
    (fun α (i : Fin (d - 1)) ↦
      (rep α * Equiv.swap (⟨i.val, by omega⟩ : Fin d) ⟨d - 1, by omega⟩).finPartition')
    (by simpa only [Fintype.card_fin, Nat.cast_sub hd, Nat.cast_one] using hq) rhs

private lemma cast_joinCutNeighborSum {d : ℕ} (f : d.Partition → ℚ) (α : d.Partition) {c₀ : ℕ}
    (hc₀ : c₀ ∈ α.parts) :
    ((α.joinCutNeighborSum f hc₀ : ℚ) : ℝ) = α.joinCutNeighborSum (fun β ↦ (f β : ℝ)) hc₀ := by
  rw [joinCutNeighborSum_def, joinCutNeighborSum_def, Rat.cast_add, Rat.cast_sum,
    Rat.cast_multiset_sum, Multiset.map_map]
  congr 1; exact congrArg Multiset.sum (Multiset.map_congr rfl fun ⟨p, hp⟩ _ ↦ by simp)

/-- **Rational uniqueness and certification theorem for `Nat.Partition.monotoneWalkSeries`.** -/
theorem eq_monotoneWalkSeries_of_join_cut_rat {n : ℕ} {q : ℚ}
    (hq : |(q : ℝ)| * (n : ℝ) < 1) {prev : n.Partition → ℚ}
    (hprev : ∀ β : n.Partition, (prev β : ℝ) = β.monotoneWalkSeries (q : ℝ))
    {f : (n + 1).Partition → ℚ}
    (hf : ∀ α : (n + 1).Partition, ∃ (c₀ : ℕ) (hc₀ : c₀ ∈ α.parts),
      f α - q * α.joinCutNeighborSum f hc₀ =
        if h1 : c₀ = 1 then prev (α.eraseOne (h1 ▸ hc₀)) else 0) :
    ∀ α : (n + 1).Partition, (f α : ℝ) = α.monotoneWalkSeries (q : ℝ) := by
  choose cOf hcOf hfeq using hf
  let rep : (n + 1).Partition → Equiv.Perm (Fin (n + 1)) := fun α ↦ α.tailContiguousRep (hcOf α)
  have hnorm : ‖(q : ℝ)‖ * (n : ℝ) < 1 := by rwa [Real.norm_eq_abs]
  have heq : (fun α : (n + 1).Partition ↦ (f α : ℝ)) =
      fun α : (n + 1).Partition ↦ α.monotoneWalkSeries (q : ℝ) := by
    refine eq_of_join_cut_rep_eq rep hnorm fun α ↦ ?_
    rw [α.sum_tailContiguousRep_mul_swap_eq_joinCutNeighborSum (fun β ↦ (f β : ℝ)) (hcOf α),
      α.sum_tailContiguousRep_mul_swap_eq_joinCutNeighborSum
        (fun β ↦ β.monotoneWalkSeries (q : ℝ)) (hcOf α),
      ← cast_joinCutNeighborSum, α.monotoneWalkSeries_sub_mul_joinCutNeighborSum (hcOf α) hq]
    have hcast := congrArg (Rat.cast : ℚ → ℝ) (hfeq α)
    rw [Rat.cast_sub, Rat.cast_mul] at hcast
    by_cases h1 : cOf α = 1
    · rw [dite_eq_left h1] at hcast ⊢; rw [hcast]; exact hprev _
    · rw [dite_eq_right h1, Rat.cast_zero] at hcast; rw [dite_eq_right h1]; exact hcast
  exact fun α ↦ congrFun heq α

/-- Companion rational certification theorem taking an explicit part-choice function
`c₀ : (n + 1).Partition → ℕ` with `hc₀ : ∀ α, c₀ α ∈ α.parts`. -/
theorem eq_monotoneWalkSeries_of_join_cut_rat_choice {n : ℕ} {q : ℚ}
    (hq : |(q : ℝ)| * (n : ℝ) < 1) {prev : n.Partition → ℚ}
    (hprev : ∀ β : n.Partition, (prev β : ℝ) = β.monotoneWalkSeries (q : ℝ))
    (c₀ : (n + 1).Partition → ℕ) (hc₀ : ∀ α, c₀ α ∈ α.parts) {f : (n + 1).Partition → ℚ}
    (hf : ∀ α : (n + 1).Partition,
      f α - q * α.joinCutNeighborSum f (hc₀ α) =
        if h1 : c₀ α = 1 then
          prev (α.eraseOne (Eq.mp (congrArg (· ∈ α.parts) h1) (hc₀ α))) else 0) :
    ∀ α : (n + 1).Partition, (f α : ℝ) = α.monotoneWalkSeries (q : ℝ) :=
  eq_monotoneWalkSeries_of_join_cut_rat hq hprev fun α ↦ ⟨c₀ α, hc₀ α, by
    have h := hf α
    by_cases h1 : c₀ α = 1
    · rw [dite_eq_left h1] at h ⊢; exact h
    · rw [dite_eq_right h1] at h ⊢; exact h⟩

end Nat.Partition
