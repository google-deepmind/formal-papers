/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.OpenProjections

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Fiber-Finiteness Locus and Injective Coordinate Pullbacks for `ℰ_n(D)`

Proves the fiber-finiteness infrastructure for Speissegger's complement-closure induction:
* `IsCompactLimit.preimage_inj` and `IsProjOpenCompact.preimage_inj`: pullbacks along injective
  coordinate maps intersected with `closedCube`.
* `IsCompactLimit.biInter_finset` and `IsCompactLimit.snoc_tuple`: finite intersections and
  `k`-tuple vertical fiber products in `ℋ_n(D)`.
* `IsProjOpenCompact.at_least_card`: `{x ∈ closedCube r | |Z_x| ≥ k} ∈ ℰ_r(D)`.
* `IsCompactLimit.exists_bad_closure_zero_volume`: for a zero-volume `Z ∈ ℋ_{r + 1}(D)`, there
  exists `N` and `W ∈ ℋ_r(D)` with `volume W = 0` containing `{x | |Z_x| > N}`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Real

private lemma ff_splitLeft_apply {p n : ℕ} (z : Fin (p + n) → ℝ) (i : Fin p) :
    OMinimalStructure.splitLeft (p := p) (n := n) z i = z (Fin.castAdd n i) := rfl

private lemma ff_splitRight_apply {p n : ℕ} (z : Fin (p + n) → ℝ) (j : Fin n) :
    OMinimalStructure.splitRight (p := p) (n := n) z j = z (Fin.natAdd p j) := rfl

private lemma step_bound_of_strictMono_step {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {t : Fin (N + 1) → ℝ} (hstep : ∀ i : Fin N, t i.castSucc + δ ≤ t i.succ)
    {i j : Fin (N + 1)} (hij : i < j) :
    t i + δ ≤ t j := by
  have hmono : Monotone t := by
    refine Fin.monotone_iff_le_succ.mpr fun a ↦ ?_
    linarith [hstep a]
  let i' : Fin N := ⟨i.val, by omega⟩
  have h1 : t i + δ ≤ t i'.succ := hstep i'
  have h2 : i'.succ ≤ j := by
    change i.val + 1 ≤ j.val
    exact Nat.succ_le_of_lt hij
  linarith [hmono h2]


/-! ### 2. Pullbacks Along Injective Coordinate Maps and `snoc_tuple` -/

private lemma exists_equiv_extending_inj {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f) :
    ∃ (_ : m + (n - m) = n) (e : Fin (m + (n - m)) ≃ Fin n),
      ∀ i : Fin m, e (Fin.castAdd (n - m) i) = f i := by
  classical
  have hle : m ≤ n := by
    simpa using Fintype.card_le_of_injective f hf
  have hdim : m + (n - m) = n := Nat.add_sub_of_le hle
  let img : Finset (Fin n) := Finset.univ.image f
  have himg_card : img.card = m := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hcompl_card : imgᶜ.card = n - m := by
    rw [Finset.card_compl, Fintype.card_fin, himg_card]
  let eC : Fin (n - m) ≃ {x : Fin n // x ∈ imgᶜ} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl_card])).symm
  let g : Fin (m + (n - m)) → Fin n := Fin.addCases f (fun j ↦ (eC j).val)
  have hg_inj : Function.Injective g := by
    intro a b
    refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) a
    · refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) b
      · intro h'
        have hi : i₁ = i₂ := hf (by simpa [g] using h')
        rw [hi]
      · intro h'
        exfalso
        have hmem : (eC j₂).val ∈ img := by
          have hfeq : f i₁ = (eC j₂).val := by simpa [g] using h'
          rw [← hfeq]; exact Finset.mem_image_of_mem f (Finset.mem_univ i₁)
        exact (Finset.mem_compl.mp (eC j₂).property) hmem
    · refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) b
      · intro h'
        exfalso
        have hmem : (eC j₁).val ∈ img := by
          have hfeq : (eC j₁).val = f i₂ := by simpa [g] using h'
          rw [hfeq]; exact Finset.mem_image_of_mem f (Finset.mem_univ i₂)
        exact (Finset.mem_compl.mp (eC j₁).property) hmem
      · intro h'
        have hj : j₁ = j₂ := eC.injective (Subtype.ext (by simpa [g] using h'))
        rw [hj]
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [hdim]⟩
  refine ⟨hdim, Equiv.ofBijective g hg_bij, fun i ↦ by simp [g]⟩

/-- Pullback of a compact limit `A ∈ ℋ_m(D)` along any injective coordinate map `f : Fin m → Fin n`
intersected with `closedCube n` belongs to `ℋ_n(D)`. -/
theorem IsCompactLimit.preimage_inj {D : OMinimalStructure} {m n : ℕ}
    {f : Fin m → Fin n} (hf : Function.Injective f) {A : Set (Fin m → ℝ)}
    (hA : IsCompactLimit D A) :
    IsCompactLimit D {z : Fin n → ℝ | z ∈ closedCube n ∧ z ∘ f ∈ A} := by
  obtain ⟨hdim, e, he⟩ := exists_equiv_extending_inj hf
  let P : Set (Fin (m + (n - m)) → ℝ) :=
    {w | OMinimalStructure.splitLeft w ∈ A ∧ OMinimalStructure.splitRight w ∈ closedCube (n - m)}
  have hP : IsCompactLimit D P := hA.prod_append (IsCompactLimit.of_closedCube D (n - m))
  let σ : Fin n ≃ Fin n := (finCongr hdim).symm.trans e
  have hstep : IsCompactLimit D {z : Fin n → ℝ | z ∘ σ ∈ {y | y ∘ Fin.cast hdim ∈ P}} :=
    (hP.cast_dim hdim).preimage_equiv σ
  have hEq : {z : Fin n → ℝ | z ∘ σ ∈ {y | y ∘ Fin.cast hdim ∈ P}} =
      {z : Fin n → ℝ | z ∈ closedCube n ∧ z ∘ f ∈ A} := by
    ext z
    have hfun : (z ∘ σ) ∘ Fin.cast hdim = z ∘ e := by ext i; simp [σ, Function.comp_apply]
    change (z ∘ σ) ∘ Fin.cast hdim ∈ P ↔ z ∈ closedCube n ∧ z ∘ f ∈ A
    rw [hfun]
    have hL : OMinimalStructure.splitLeft (p := m) (n := n - m) (z ∘ e) = z ∘ f := by
      ext i; simp [ff_splitLeft_apply, he i]
    constructor
    · rintro ⟨hzA, hzR⟩
      rw [hL] at hzA
      refine ⟨?_, hzA⟩
      rw [mem_closedCube]
      intro a
      let k := e.symm a
      have hk : e k = a := e.apply_symm_apply a
      rw [← hk]
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · rw [he i]
        exact (mem_closedCube.mp (hA.subset_closedCube hzA)) i
      · exact (mem_closedCube.mp hzR) j
    · rintro ⟨hzc, hzf⟩
      refine ⟨by rw [hL]; exact hzf, ?_⟩
      rw [mem_closedCube]
      intro j
      exact (mem_closedCube.mp hzc) (e (Fin.natAdd m j))
  rwa [hEq] at hstep

/-- Pullback of `X ∈ ℰ_m(D)` along any injective coordinate map `f : Fin m → Fin n` intersected with
`closedCube n` belongs to `ℰ_n(D)`. -/
theorem IsProjOpenCompact.preimage_inj {D : OMinimalStructure} {m n : ℕ}
    {f : Fin m → Fin n} (hf : Function.Injective f) {X : Set (Fin m → ℝ)}
    (hX : IsProjOpenCompact D X) :
    IsProjOpenCompact D {z : Fin n → ℝ | z ∈ closedCube n ∧ z ∘ f ∈ X} := by
  obtain ⟨hdim, e, he⟩ := exists_equiv_extending_inj hf
  let P : Set (Fin (m + (n - m)) → ℝ) :=
    {w | OMinimalStructure.splitLeft w ∈ X ∧ OMinimalStructure.splitRight w ∈ closedCube (n - m)}
  have hP : IsProjOpenCompact D P := hX.prod_append (IsProjOpenCompact.of_closedCube D (n - m))
  let σ : Fin n ≃ Fin n := (finCongr hdim).symm.trans e
  have hstep : IsProjOpenCompact D {z : Fin n → ℝ | z ∘ σ ∈ {y | y ∘ Fin.cast hdim ∈ P}} :=
    (hP.cast_dim hdim).preimage_equiv σ
  have hEq : {z : Fin n → ℝ | z ∘ σ ∈ {y | y ∘ Fin.cast hdim ∈ P}} =
      {z : Fin n → ℝ | z ∈ closedCube n ∧ z ∘ f ∈ X} := by
    ext z
    have hfun : (z ∘ σ) ∘ Fin.cast hdim = z ∘ e := by ext i; simp [σ, Function.comp_apply]
    change (z ∘ σ) ∘ Fin.cast hdim ∈ P ↔ z ∈ closedCube n ∧ z ∘ f ∈ X
    rw [hfun]
    have hL : OMinimalStructure.splitLeft (p := m) (n := n - m) (z ∘ e) = z ∘ f := by
      ext i; simp [ff_splitLeft_apply, he i]
    constructor
    · rintro ⟨hzX, hzR⟩
      rw [hL] at hzX
      refine ⟨?_, hzX⟩
      rw [mem_closedCube]
      intro a
      let k := e.symm a
      have hk : e k = a := e.apply_symm_apply a
      rw [← hk]
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · rw [he i]
        exact (mem_closedCube.mp (hX.subset_closedCube hzX)) i
      · exact (mem_closedCube.mp hzR) j
    · rintro ⟨hzc, hzf⟩
      refine ⟨by rw [hL]; exact hzf, ?_⟩
      rw [mem_closedCube]
      intro j
      exact (mem_closedCube.mp hzc) (e (Fin.natAdd m j))
  rwa [hEq] at hstep

/-- Finite intersection of `IsCompactLimit` sets indexed by a `Finset` is `IsCompactLimit`
(when intersected with `closedCube n`). -/
theorem IsCompactLimit.biInter_finset {D : OMinimalStructure} {n : ℕ} {ι : Type*}
    (s : Finset ι) {F : ι → Set (Fin n → ℝ)} (hF : ∀ i ∈ s, IsCompactLimit D (F i)) :
    IsCompactLimit D (closedCube n ∩ ⋂ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using IsCompactLimit.of_closedCube D n
  | insert a s ha ih =>
    have hEq : closedCube n ∩ ⋂ i ∈ insert a s, F i =
        F a ∩ (closedCube n ∩ ⋂ i ∈ s, F i) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert]
      constructor
      · rintro ⟨hc, hall⟩
        exact ⟨hall a (Or.inl rfl), hc, fun i hi ↦ hall i (Or.inr hi)⟩
      · rintro ⟨haF, hc, hrest⟩
        refine ⟨hc, fun i hi ↦ ?_⟩
        rcases hi with rfl | hi'
        · exact haF
        · exact hrest i hi'
    rw [hEq]
    exact (hF a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- For `Z ∈ ℋ_{r + 1}(D)` and `k : ℕ`, the set of `(x, t) ∈ closedCube (r + k)` with
`Fin.snoc x (t i) ∈ Z` for all `i : Fin k` lies in `ℋ_{r + k}(D)`. -/
theorem IsCompactLimit.snoc_tuple {D : OMinimalStructure} {r k : ℕ}
    {Z : Set (Fin (r + 1) → ℝ)} (hZ : IsCompactLimit D Z) :
    IsCompactLimit D {z : Fin (r + k) → ℝ | z ∈ closedCube (r + k) ∧
      ∀ i : Fin k, Fin.snoc (OMinimalStructure.splitLeft (p := r) (n := k) z)
        (OMinimalStructure.splitRight (p := r) (n := k) z i) ∈ Z} := by
  let f : Fin k → Fin (r + 1) → Fin (r + k) := fun i ↦
    Fin.lastCases (Fin.natAdd r i) (fun a ↦ Fin.castAdd k a)
  have hf_inj : ∀ i : Fin k, Function.Injective (f i) := fun i ↦ by
    intro a b
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a
    · refine Fin.lastCases (fun _ ↦ rfl) (fun b' h' ↦ ?_) b
      exfalso
      have hval : r + i.val = b'.val := by
        simpa [f] using congrArg Fin.val h'
      omega
    · refine Fin.lastCases (fun h' ↦ ?_) (fun b' h' ↦ ?_) b
      · exfalso
        have hval : a'.val = r + i.val := by
          simpa [f] using congrArg Fin.val h'
        omega
      · have hval : a'.val = b'.val := by
          simpa [f] using congrArg Fin.val h'
        exact congrArg Fin.castSucc (Fin.ext hval)
  have hS : ∀ i : Fin k, IsCompactLimit D {z : Fin (r + k) → ℝ |
      z ∈ closedCube (r + k) ∧ z ∘ f i ∈ Z} := fun i ↦ hZ.preimage_inj (hf_inj i)
  have hInter := IsCompactLimit.biInter_finset (Finset.univ : Finset (Fin k))
    (fun i _ ↦ hS i)
  have hEq : closedCube (r + k) ∩ ⋂ i ∈ (Finset.univ : Finset (Fin k)),
      {z : Fin (r + k) → ℝ | z ∈ closedCube (r + k) ∧ z ∘ f i ∈ Z} =
      {z : Fin (r + k) → ℝ | z ∈ closedCube (r + k) ∧
        ∀ i : Fin k, Fin.snoc (OMinimalStructure.splitLeft (p := r) (n := k) z)
          (OMinimalStructure.splitRight (p := r) (n := k) z i) ∈ Z} := by
    ext z
    have hfun : ∀ i : Fin k, z ∘ f i =
        Fin.snoc (OMinimalStructure.splitLeft (p := r) (n := k) z)
          (OMinimalStructure.splitRight (p := r) (n := k) z i) := fun i ↦ by
      ext idx
      refine Fin.lastCases ?_ (fun a ↦ ?_) idx
      · simp [f, ff_splitRight_apply]
      · simp [f, ff_splitLeft_apply]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ, forall_true_left,
      Set.mem_ofPred_eq, hfun]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ (h2 i).2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ ⟨h1, h2 i⟩⟩⟩
  rwa [hEq] at hInter

/-- Open `D`-definable condition `StrictMono (splitRight z)` on `Fin (p + k) → ℝ`. -/
theorem isDefinable_and_isOpen_strictMono_right (D : OMinimalStructure) (p k : ℕ) :
    D.IsDefinable {z : Fin (p + k) → ℝ |
        StrictMono (OMinimalStructure.splitRight (p := p) (n := k) z)} ∧
      IsOpen {z : Fin (p + k) → ℝ |
        StrictMono (OMinimalStructure.splitRight (p := p) (n := k) z)} := by
  cases k with
  | zero =>
    have hEq : {z : Fin (p + 0) → ℝ |
        StrictMono (OMinimalStructure.splitRight (p := p) (n := 0) z)} = Set.univ := by
      ext z; simp [StrictMono]
    rw [hEq]
    exact ⟨OMinimalStructure.IsDefinable.univ D _, isOpen_univ⟩
  | succ m =>
    have hEq : {z : Fin (p + (m + 1)) → ℝ |
        StrictMono (OMinimalStructure.splitRight (p := p) (n := m + 1) z)} =
        ⋂ i : Fin m, {z : Fin (p + (m + 1)) → ℝ |
          z (Fin.natAdd p i.castSucc) < z (Fin.natAdd p i.succ)} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Fin.strictMono_iff_lt_succ,
        ff_splitRight_apply]
    rw [hEq]
    refine ⟨OMinimalStructure.IsDefinable.iInter_fin fun i ↦
        OMinimalStructure.IsDefinable.lt_coord D (Fin.natAdd p i.castSucc) (Fin.natAdd p i.succ),
      isOpen_iInter_of_finite fun i ↦
        isOpen_lt (continuous_apply _) (continuous_apply _)⟩

/-- For `Z ∈ ℋ_{r + 1}(D)` and `k : ℕ`, the set `E_k := {x ∈ closedCube r | |Z_x| ≥ k}` lies in
`ℰ_r(D)`. -/
theorem IsProjOpenCompact.at_least_card {D : OMinimalStructure} {r : ℕ}
    {Z : Set (Fin (r + 1) → ℝ)} (hZ : IsCompactLimit D Z) (k : ℕ) :
    IsProjOpenCompact D {x : Fin r → ℝ | x ∈ closedCube r ∧
      ∃ t : Fin k → ℝ, StrictMono t ∧ ∀ i : Fin k, Fin.snoc x (t i) ∈ Z} := by
  let A : Set (Fin (r + k) → ℝ) := {z | z ∈ closedCube (r + k) ∧
    ∀ i : Fin k, Fin.snoc (OMinimalStructure.splitLeft (p := r) (n := k) z)
      (OMinimalStructure.splitRight (p := r) (n := k) z i) ∈ Z}
  let U : Set (Fin (r + k) → ℝ) :=
    {z | StrictMono (OMinimalStructure.splitRight (p := r) (n := k) z)}
  have hA : IsCompactLimit D A := hZ.snoc_tuple
  obtain ⟨hU_def, hU_open⟩ := isDefinable_and_isOpen_strictMono_right D r k
  refine ⟨k, A, U, hA, hU_def, hU_open, ?_⟩
  ext x
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, A, U]
  constructor
  · rintro ⟨hx_cube, t, ht_sm, ht_Z⟩
    refine ⟨Fin.append x t, ⟨⟨?_, ?_⟩, ?_⟩, OMinimalStructure.splitLeft_append x t⟩
    · rw [mem_closedCube]
      intro idx
      refine Fin.addCases (fun a ↦ ?_) (fun i ↦ ?_) idx
      · simpa using (mem_closedCube.mp hx_cube) a
      · have hi := (mem_closedCube.mp (hZ.subset_closedCube (ht_Z i))) (Fin.last r)
        simpa using hi
    · intro i
      simpa [OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append] using ht_Z i
    · simpa [OMinimalStructure.splitRight_append] using ht_sm
  · rintro ⟨z, ⟨⟨hz_cube, hz_Z⟩, hz_sm⟩, rfl⟩
    refine ⟨?_, OMinimalStructure.splitRight (p := r) (n := k) z, hz_sm, hz_Z⟩
    rw [mem_closedCube]; intro a
    exact (mem_closedCube.mp hz_cube) (Fin.castAdd k a)

/-! ### 3. Fiber-Finiteness Locus `W ∈ ℋ_r(D)` of Measure Zero -/

/-- **Fiber-Finiteness Lemma**: for every zero-volume compact limit `Z ∈ ℋ_{r + 1}(D)`, there
exist `N : ℕ` and a zero-volume compact limit `W ∈ ℋ_r(D)` such that for every
`x ∈ closedCube r \ W`, the 1D fiber `{t : ℝ | Fin.snoc x t ∈ Z}` is finite of cardinality `≤ N`. -/
theorem IsCompactLimit.exists_bad_closure_zero_volume {D : OMinimalStructure} {r : ℕ}
    {Z : Set (Fin (r + 1) → ℝ)} (hZ : IsCompactLimit D Z) (hvol : volume Z = 0) :
    ∃ (N : ℕ) (W : Set (Fin r → ℝ)),
      IsCompactLimit D W ∧ volume W = 0 ∧
      ∀ x ∈ closedCube r \ W,
        ¬ ∃ t : Fin (N + 1) → ℝ, StrictMono t ∧ ∀ i, Fin.snoc x (t i) ∈ Z := by
  -- 1. Uniform component bound `N` on 1D fibers `{t | Fin.snoc x t ∈ Z}`.
  obtain ⟨N, hN_raw⟩ := hZ.uniform_fiber_components (p := r) (q := 1)
  have hN : ∀ x : Fin r → ℝ, HasBoundedComponents N {t : ℝ | Fin.snoc x t ∈ Z} := fun x ↦ by
    obtain ⟨s, hscard, hs_sub, hs_cov⟩ := hN_raw x
    let e1 : (Fin 1 → ℝ) ≃ₜ ℝ :=
      { toFun := fun v ↦ v 0
        invFun := fun t _ ↦ t
        left_inv := fun v ↦ by ext a; rw [Subsingleton.elim a 0]
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_apply 0
        continuous_invFun := continuous_pi fun _ ↦ continuous_id }
    have himg : e1 '' {y : Fin 1 → ℝ | Fin.append x y ∈ Z} = {t : ℝ | Fin.snoc x t ∈ Z} := by
      ext t
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      have hlast : Fin.last r = Fin.natAdd r (0 : Fin 1) := by ext; simp
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hfun : Fin.snoc x (e1 y) = Fin.append x y := by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · rw [Fin.snoc_last, hlast, Fin.append_right]; rfl
          · have hcs : j.castSucc = Fin.castAdd 1 j := rfl
            rw [Fin.snoc_castSucc, hcs, Fin.append_left]
        rwa [hfun]
      · intro ht
        refine ⟨fun _ ↦ t, ?_, rfl⟩
        have hfun : Fin.append x (fun _ : Fin 1 ↦ t) = Fin.snoc x t := by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · rw [Fin.snoc_last, hlast, Fin.append_right]
          · have hcs : j.castSucc = Fin.castAdd 1 j := rfl
            rw [Fin.snoc_castSucc, hcs, Fin.append_left]
        rwa [hfun]
    rw [← himg]
    classical
    refine ⟨s.image e1, Finset.card_image_le.trans hscard, ?_, ?_⟩
    · intro t ht
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
      exact ⟨y, hs_sub hy, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨y₀, hy₀s, hy₀c⟩ := hs_cov y hy
      refine ⟨e1 y₀, Finset.mem_image_of_mem e1 hy₀s, ?_⟩
      exact (isPreconnected_connectedComponentIn.image e1 e1.continuous.continuousOn)
        |>.subset_connectedComponentIn ⟨y, mem_connectedComponentIn hy, rfl⟩
          (Set.image_mono (connectedComponentIn_subset _ _)) ⟨y₀, hy₀c, rfl⟩
  -- 2. Define `Bad ∈ ℰ_r(D)` and its closed monotone exhaustion `B m`.
  let Bad : Set (Fin r → ℝ) := {x | x ∈ closedCube r ∧
    ∃ t : Fin (N + 1) → ℝ, StrictMono t ∧ ∀ i, Fin.snoc x (t i) ∈ Z}
  have hBad_E : IsProjOpenCompact D Bad := IsProjOpenCompact.at_least_card hZ (N + 1)
  let B : ℕ → Set (Fin r → ℝ) := fun m ↦ {x | x ∈ closedCube r ∧
    ∃ t : Fin (N + 1) → ℝ, (∀ i, Fin.snoc x (t i) ∈ Z) ∧
      ∀ i : Fin N, t i.castSucc + 1 / ((m : ℝ) + 2) ≤ t i.succ}
  have hB_mono : Monotone B := fun m₁ m₂ hm x ⟨hxc, t, htZ, hstep⟩ ↦ by
    have hle : (1 : ℝ) / ((m₂ : ℝ) + 2) ≤ 1 / ((m₁ : ℝ) + 2) := by gcongr
    exact ⟨hxc, t, htZ, fun i ↦ by linarith [hstep i]⟩
  have hB_iUnion : ⋃ m, B m = Bad := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, B, Bad]
    constructor
    · rintro ⟨m, hxc, t, htZ, hstep⟩
      refine ⟨hxc, t, Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_, htZ⟩
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      linarith [hstep i]
    · rintro ⟨hxc, t, ht_sm, htZ⟩
      by_cases hN0 : N = 0
      · subst hN0
        exact ⟨0, hxc, t, htZ, fun i ↦ Fin.elim0 i⟩
      · have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero hN0⟩, Finset.mem_univ _⟩
        let gaps : Finset ℝ := (Finset.univ : Finset (Fin N)).image
          (fun i ↦ t i.succ - t i.castSucc)
        let δ : ℝ := gaps.min' (hne.image _)
        have hδ_pos : 0 < δ := by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem gaps (hne.image _))
          change 0 < gaps.min' (hne.image _)
          rw [← hi]
          exact sub_pos.mpr (ht_sm i.castSucc_lt_succ)
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
        refine ⟨m, hxc, t, htZ, fun i ↦ ?_⟩
        have hgap : δ ≤ t i.succ - t i.castSucc :=
          Finset.min'_le gaps _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have hinv : 1 / ((m : ℝ) + 2) ≤ δ := by
          have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
          rw [div_le_iff₀ hpos]
          have h1 : 1 / δ < (m : ℝ) + 2 := by linarith
          have h2 := (div_lt_iff₀ hδ_pos).mp h1
          linarith
        linarith
  -- 3. Package `B m` as fibers of a single compact limit `M_proj ∈ ℋ_{1 + r}(D)`.
  let K_big : Set (Fin (r + (N + 1)) → ℝ) := {z | z ∈ closedCube (r + (N + 1)) ∧
    ∀ i : Fin (N + 1), Fin.snoc (OMinimalStructure.splitLeft (p := r) (n := N + 1) z)
      (OMinimalStructure.splitRight (p := r) (n := N + 1) z i) ∈ Z}
  have hK_big : IsCompactLimit D K_big := hZ.snoc_tuple
  let d : ℕ := r + (N + 1)
  let G_step : Set (Fin (1 + d) → ℝ) := {q | q ∈ closedCube (1 + d) ∧
    ∀ i : Fin N, q (Fin.natAdd 1 (Fin.natAdd r i.castSucc)) + q (Fin.castAdd d (0 : Fin 1)) ≤
      q (Fin.natAdd 1 (Fin.natAdd r i.succ))}
  have hG_def : D.IsDefinable G_step := by
    have hstep_i : ∀ i : Fin N, D.IsDefinable {q : Fin (1 + d) → ℝ |
        q (Fin.natAdd 1 (Fin.natAdd r i.castSucc)) + q (Fin.castAdd d (0 : Fin 1)) ≤
          q (Fin.natAdd 1 (Fin.natAdd r i.succ))} := fun i ↦ by
      have hu := OMinimalStructure.IsDefinable.univ D (1 + d)
      have hf := (OMinimalStructure.IsDefinableFun.proj hu
        (Fin.natAdd 1 (Fin.natAdd r i.castSucc))).add
        (OMinimalStructure.IsDefinableFun.proj hu (Fin.castAdd d (0 : Fin 1)))
      have hg := OMinimalStructure.IsDefinableFun.proj hu (Fin.natAdd 1 (Fin.natAdd r i.succ))
      exact (OMinimalStructure.IsDefinable.le_fun hf hg).of_eq (by
        ext q; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and])
    have hEq : G_step = closedCube (1 + d) ∩ ⋂ i : Fin N, {q : Fin (1 + d) → ℝ |
        q (Fin.natAdd 1 (Fin.natAdd r i.castSucc)) + q (Fin.castAdd d (0 : Fin 1)) ≤
          q (Fin.natAdd 1 (Fin.natAdd r i.succ))} := by
      ext q; simp only [G_step, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hEq]
    exact (isDefinable_closedCube D (1 + d)).inter
      (OMinimalStructure.IsDefinable.iInter_fin hstep_i)
  have hG_cl : IsClosed G_step := by
    have hEq : G_step = closedCube (1 + d) ∩ ⋂ i : Fin N, {q : Fin (1 + d) → ℝ |
        q (Fin.natAdd 1 (Fin.natAdd r i.castSucc)) + q (Fin.castAdd d (0 : Fin 1)) ≤
          q (Fin.natAdd 1 (Fin.natAdd r i.succ))} := by
      ext q; simp only [G_step, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hEq]
    exact (isClosed_closedCube (1 + d)).inter (isClosed_iInter fun i ↦
      isClosed_le
        ((continuous_apply (Fin.natAdd 1 (Fin.natAdd r i.castSucc))).add
          (continuous_apply (Fin.castAdd d (0 : Fin 1))))
        (continuous_apply (Fin.natAdd 1 (Fin.natAdd r i.succ))))
  have hG_lim : IsCompactLimit D G_step :=
    IsCompactLimit.definable_closed hG_def (fun _ h ↦ h.1) hG_cl
  let M_big : Set (Fin (1 + d) → ℝ) :=
    {q | OMinimalStructure.splitLeft q ∈ closedCube 1 ∧
      OMinimalStructure.splitRight q ∈ K_big} ∩ G_step
  have hM_big : IsCompactLimit D M_big :=
    ((IsCompactLimit.of_closedCube D 1).prod_append hK_big).inter hG_lim
  let hdim : 1 + d = (1 + r) + (N + 1) := (Nat.add_assoc 1 r (N + 1)).symm
  let M_proj : Set (Fin (1 + r) → ℝ) :=
    OMinimalStructure.splitLeft (p := 1 + r) (n := N + 1) '' {q | q ∘ Fin.cast hdim ∈ M_big}
  have hM_proj : IsCompactLimit D M_proj := (hM_big.cast_dim hdim).proj_splitLeft
  have hB_fib : ∀ m : ℕ,
      {x : Fin r → ℝ | Fin.append (fun _ : Fin 1 ↦ 1 / ((m : ℝ) + 2)) x ∈ M_proj} = B m := by
    intro m; ext x
    simp only [Set.mem_ofPred_eq, M_proj, Set.mem_image, M_big, Set.mem_inter_iff, K_big, G_step, B]
    have hcast0 : Fin.cast hdim (Fin.castAdd d (0 : Fin 1)) =
        Fin.castAdd (N + 1) (Fin.castAdd r (0 : Fin 1)) := by ext; simp [d]
    have hcastx : ∀ a : Fin r, Fin.cast hdim (Fin.natAdd 1 (Fin.castAdd (N + 1) a)) =
        Fin.castAdd (N + 1) (Fin.natAdd 1 a) := fun a ↦ by ext; simp
    have hcastt : ∀ i : Fin (N + 1), Fin.cast hdim (Fin.natAdd 1 (Fin.natAdd r i)) =
        Fin.natAdd (1 + r) i := fun i ↦ by ext; simp; omega
    constructor
    · rintro ⟨q, ⟨⟨_, hqK⟩, _, hqstep⟩, hqx⟩
      have h0 : q (Fin.castAdd (N + 1) (Fin.castAdd r (0 : Fin 1))) = 1 / ((m : ℝ) + 2) := by
        have h := congrFun hqx (Fin.castAdd r (0 : Fin 1))
        simpa [ff_splitLeft_apply] using h
      have hxa : ∀ a : Fin r, q (Fin.castAdd (N + 1) (Fin.natAdd 1 a)) = x a := fun a ↦ by
        have h := congrFun hqx (Fin.natAdd 1 a)
        simpa [ff_splitLeft_apply] using h
      have hL : OMinimalStructure.splitLeft (p := r) (n := N + 1)
          (OMinimalStructure.splitRight (p := 1) (n := d) (q ∘ Fin.cast hdim)) = x := by
        ext a
        simpa [ff_splitLeft_apply, ff_splitRight_apply, hcastx a] using hxa a
      refine ⟨?_, OMinimalStructure.splitRight (p := r) (n := N + 1)
          (OMinimalStructure.splitRight (p := 1) (n := d) (q ∘ Fin.cast hdim)), ?_, ?_⟩
      · rw [mem_closedCube]; intro a
        have ha := (mem_closedCube.mp hqK.1) (Fin.castAdd (N + 1) a)
        simpa [ff_splitRight_apply, hcastx a, hxa a] using ha
      · intro i; rw [← hL]; exact hqK.2 i
      · intro i
        have hi := hqstep i
        simpa [ff_splitRight_apply, hcast0, h0] using hi
    · rintro ⟨hx_cube, t, htZ, hstep⟩
      let q : Fin ((1 + r) + (N + 1)) → ℝ :=
        Fin.append (fun _ : Fin 1 ↦ 1 / ((m : ℝ) + 2)) (Fin.append x t) ∘ Fin.cast hdim.symm
      have hqc : q ∘ Fin.cast hdim =
          Fin.append (fun _ : Fin 1 ↦ 1 / ((m : ℝ) + 2)) (Fin.append x t) := by
        ext k; simp [q]
      have hδ_mem : (1 : ℝ) / ((m : ℝ) + 2) ∈ Set.Icc (-1 : ℝ) 1 := by
        constructor
        · have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
          linarith
        · rw [div_le_one (by positivity)]; linarith
      have hxt_cube : Fin.append x t ∈ closedCube d := by
        rw [mem_closedCube]; intro k
        refine Fin.addCases (fun a ↦ ?_) (fun i ↦ ?_) k
        · simpa [d] using (mem_closedCube.mp hx_cube) a
        · have hi := (mem_closedCube.mp (hZ.subset_closedCube (htZ i))) (Fin.last r)
          simpa [d] using hi
      refine ⟨q, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · rw [hqc, mem_closedCube]; intro a; simpa [ff_splitLeft_apply, d] using hδ_mem
      · rw [hqc]
        refine ⟨by simpa [OMinimalStructure.splitRight_append] using hxt_cube, fun i ↦ ?_⟩
        simpa [OMinimalStructure.splitRight_append, OMinimalStructure.splitLeft_append] using htZ i
      · rw [hqc, mem_closedCube]; intro k
        refine Fin.addCases (fun _ ↦ by simpa [d] using hδ_mem) (fun j ↦ ?_) k
        simpa [d] using (mem_closedCube.mp hxt_cube) j
      · intro i
        rw [hqc]
        have h0' : Fin.append (fun _ : Fin 1 ↦ 1 / ((m : ℝ) + 2)) (Fin.append x t)
            (Fin.castAdd d (0 : Fin 1)) = 1 / ((m : ℝ) + 2) := by simp [d]
        have hcs : Fin.append (fun _ : Fin 1 ↦ 1 / ((m : ℝ) + 2)) (Fin.append x t)
            (Fin.natAdd 1 (Fin.natAdd r i.castSucc)) = t i.castSucc := by simp
        have hsc : Fin.append (fun _ : Fin 1 ↦ 1 / ((m : ℝ) + 2)) (Fin.append x t)
            (Fin.natAdd 1 (Fin.natAdd r i.succ)) = t i.succ := by simp
        rw [h0', hcs, hsc]; exact hstep i
      · ext k
        refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) k
        · have ha0 : a = 0 := Subsingleton.elim a 0; subst ha0
          have hc : Fin.cast hdim.symm (Fin.castAdd (N + 1) (Fin.castAdd r (0 : Fin 1))) =
              Fin.castAdd d (0 : Fin 1) := by ext; simp [d]
          simp [q, ff_splitLeft_apply, hc, d]
        · have hc : Fin.cast hdim.symm (Fin.castAdd (N + 1) (Fin.natAdd 1 a)) =
              Fin.natAdd 1 (Fin.castAdd (N + 1) a) := by ext; simp
          simp [q, ff_splitLeft_apply, hc, d]
  have hB_cl : ∀ m, IsClosed (B m) := fun m ↦ by
    rw [← hB_fib m]; exact (hM_proj.fiber_left_one _).isClosed
  -- 4. Deduce `W := closure Bad ∈ ℋ_r(D)` via `exists_fiber_approx_fixed_data`.
  let W : Set (Fin r → ℝ) := closure Bad
  have hW_lim : IsCompactLimit D W := by
    have hW_sub : W ⊆ closedCube r :=
      closure_minimal (fun _ h ↦ h.1) (isClosed_closedCube r)
    have hB_lim : HausdorffLimit B W := by
      change HausdorffLimit B (closure Bad)
      rw [← hB_iUnion]
      exact HausdorffLimit.of_monotone_iUnion (fun m _ h ↦ h.1) hB_mono
    obtain ⟨p', r', k', S', U', a', L', hS', hU', hUo', ha', hac', hanz', hL', hfib⟩ :=
      hM_proj.exists_fiber_approx_fixed_data
    let F' : (Fin p' → ℝ) → Set (Fin r → ℝ) := fun w ↦
      (OMinimalStructure.splitLeft (p := r) (n := r') ∘ OMinimalStructure.squashPi) ''
        {y : Fin (r + r') → ℝ | Fin.append w y ∈ S' ∧ ∀ j : Fin k', y ∈ L' j}
    have hpick : ∀ m : ℕ, ∃ w : Fin p' → ℝ,
        (∀ x ∈ F' w, ∃ y ∈ B m, dist x y < 1 / ((m : ℝ) + 1)) ∧
        (∀ y ∈ B m, ∃ x ∈ F' w, dist x y < 1 / ((m : ℝ) + 1)) := fun m ↦ by
      obtain ⟨w_seq, hw_lim⟩ := hfib (1 / ((m : ℝ) + 2))
      rw [hB_fib m] at hw_lim
      obtain ⟨M, hM⟩ := hw_lim (1 / ((m : ℝ) + 1)) (by positivity)
      exact ⟨w_seq M, (hM M le_rfl).1, (hM M le_rfl).2⟩
    choose w_diag hwfwd hwbwd using hpick
    have hW_hl : HausdorffLimit (fun m ↦ F' (w_diag m)) W := by
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hB_lim (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
      refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
      have hm1 : N₁ ≤ m := le_of_max_le_left hm
      have hm2 : (N₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_max_le_right hm
      have hinv : 1 / ((m : ℝ) + 1) < ε / 2 := by
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have h1 : 2 / ε < (m : ℝ) + 1 := by linarith
        have h2 := (div_lt_iff₀ hε).mp h1
        linarith
      refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
      · obtain ⟨y, hyB, hxy⟩ := hwfwd m x hx
        obtain ⟨z, hzW, hyz⟩ := (hN₁ m hm1).1 y hyB
        exact ⟨z, hzW, (dist_triangle x y z).trans_lt (by linarith)⟩
      · obtain ⟨y, hyB, hyz⟩ := (hN₁ m hm1).2 z hz
        obtain ⟨x, hxF, hxy⟩ := hwbwd m y hyB
        exact ⟨x, hxF, (dist_triangle x y z).trans_lt (by linarith)⟩
    exact ⟨hW_sub, isClosed_closure, p', r', k', S', U', a', L', w_diag,
      hS', hU', hUo', ha', hac', hanz', hL', hW_hl⟩
  -- 5. Show `interior W = ∅` via Frontier Measure-Zero, Baire Category, Pigeonhole, and Fubini.
  have hW_int : interior W = ∅ := by
    by_contra hne
    have hint_ne : (interior W).Nonempty := Set.ne_empty_iff_nonempty.mp hne
    obtain ⟨Y, hY_lim, hY_fr, hY_vol⟩ := hBad_E.exists_frontier_subset_zero_volume
    have hY_int : interior Y = ∅ := interior_eq_empty_of_volume_eq_zero hY_vol
    let U₀ : Set (Fin r → ℝ) := interior W \ Y
    have hU₀_open : IsOpen U₀ := isOpen_interior.sdiff hY_lim.isClosed
    have hU₀_ne : U₀.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : interior W ⊆ Y := Set.sdiff_eq_empty.mp hemp
      have hsub2 : interior W ⊆ interior Y := interior_maximal hsub isOpen_interior
      rw [hY_int] at hsub2
      obtain ⟨x, hx⟩ := hint_ne
      exact hsub2 hx
    have hU₀_sub : U₀ ⊆ ⋃ m, B m := fun x ⟨hxW, hxY⟩ ↦ by
      rw [hB_iUnion]
      have hxcl : x ∈ closure Bad := interior_subset hxW
      have hxnotfr : x ∉ frontier Bad := fun h ↦ hxY (hY_fr h)
      have hxint : x ∈ interior Bad := by
        by_contra hni; exact hxnotfr ⟨hxcl, hni⟩
      exact interior_subset hxint
    -- By Baire Category, some closed `B m` has nonempty interior!
    have hex_m : ∃ m : ℕ, (interior (B m)).Nonempty := by
      by_contra hall
      push Not at hall
      have hdense : ∀ m : ℕ, Dense (B m)ᶜ := fun m ↦
        dense_iff_closure_eq.mpr (by rw [closure_compl, hall m, compl_empty])
      have hd_inter : Dense (⋂ m : ℕ, (B m)ᶜ) :=
        dense_iInter_of_isOpen (fun m ↦ (hB_cl m).isOpen_compl) hdense
      obtain ⟨x, hxU₀, hx_inter⟩ := hd_inter.inter_open_nonempty U₀ hU₀_open hU₀_ne
      obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hU₀_sub hxU₀)
      exact (Set.mem_iInter.mp hx_inter m) hxm
    obtain ⟨m, hVm_ne⟩ := hex_m
    let V : Set (Fin r → ℝ) := interior (B m)
    have hV_pos : 0 < volume V := isOpen_interior.measure_pos volume hVm_ne
    -- Every `x ∈ V` has positive 1D fiber measure `volume {s | Fin.snoc x s ∈ Z} ≥ 1 / (m + 2)`.
    have hV_sub_pos : V ⊆ {x : Fin r → ℝ | volume {s : ℝ | Fin.snoc x s ∈ Z} ≠ 0} := by
      intro x hxV
      have hxB : x ∈ B m := interior_subset hxV
      obtain ⟨_, t, htZ, hstep⟩ := hxB
      obtain ⟨s, hscard, _, hscov⟩ := hN x
      have hmap_ex : ∀ i : Fin (N + 1),
          ∃ y : ℝ, y ∈ s ∧ y ∈ connectedComponentIn {u : ℝ | Fin.snoc x u ∈ Z} (t i) :=
        fun i ↦ hscov (t i) (htZ i)
      choose f hfs hfc using hmap_ex
      have hlt_card : s.card < (Finset.univ : Finset (Fin (N + 1))).card := by
        rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨i, _, j, _, hij_ne, hfij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card
        (fun i _ ↦ hfs i)
      have hsame : ∀ a b : Fin (N + 1), a < b → f a = f b →
          volume {u : ℝ | Fin.snoc x u ∈ Z} ≠ 0 := fun a b hab hfab ↦ by
        have hca : connectedComponentIn {u : ℝ | Fin.snoc x u ∈ Z} (t a) =
            connectedComponentIn {u : ℝ | Fin.snoc x u ∈ Z} (f a) :=
          connectedComponentIn_eq (hfc a)
        have hcb : connectedComponentIn {u : ℝ | Fin.snoc x u ∈ Z} (t b) =
            connectedComponentIn {u : ℝ | Fin.snoc x u ∈ Z} (f a) :=
          hfab ▸ connectedComponentIn_eq (hfc b)
        have hta_mem : t a ∈ connectedComponentIn {u : ℝ | Fin.snoc x u ∈ Z} (f a) := by
          rw [← hca]; exact mem_connectedComponentIn (htZ a)
        have htb_mem : t b ∈ connectedComponentIn {u : ℝ | Fin.snoc x u ∈ Z} (f a) := by
          rw [← hcb]; exact mem_connectedComponentIn (htZ b)
        have hIcc_sub : Set.Icc (t a) (t b) ⊆ {u : ℝ | Fin.snoc x u ∈ Z} :=
          (isPreconnected_connectedComponentIn.ordConnected.out hta_mem htb_mem).trans
            (connectedComponentIn_subset _ _)
        have hgap : t a + 1 / ((m : ℝ) + 2) ≤ t b :=
          step_bound_of_strictMono_step (by positivity) hstep hab
        have hpos_len : (0 : ℝ) < t b - t a := by
          have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
          linarith
        have hvol_Icc : 0 < volume (Set.Icc (t a) (t b)) := by
          rw [Real.volume_Icc]
          exact ENNReal.ofReal_pos.mpr hpos_len
        exact ne_of_gt (hvol_Icc.trans_le (measure_mono hIcc_sub))
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · exact hsame i j hlt hfij
      · exact hsame j i hgt hfij.symm
    have hnull : volume {x : Fin r → ℝ | volume {s : ℝ | Fin.snoc x s ∈ Z} ≠ 0} = 0 := by
      simpa [ae_iff] using measure_ae_null_init hvol
    have hV_zero : volume V = 0 := measure_mono_null hV_sub_pos hnull
    rw [hV_zero] at hV_pos
    exact lt_irrefl 0 hV_pos
  refine ⟨N, W, hW_lim, hW_lim.interior_eq_empty_iff_volume_eq_zero.mp hW_int, fun x hx ↦ ?_⟩
  rintro ⟨t, ht_sm, htZ⟩
  exact hx.2 (subset_closure ⟨hx.1, t, ht_sm, htZ⟩)


end Real
