module

public import PaperLib.Order.Extension.PreferenceContour
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin

import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Additive State-Dependent Utility Representations under Finite Cancellation

This module develops the finite Scott–Kraft / Blume–Easley–Halpern additive state-dependent
utility representation theorem from the finite cancellation axiom, together with finite
total-preorder well-order extension lemmas with optional pinned minimum and product fiberwise
tie-breaking:

1. **Cancellation along a state-outcome map**: `Order.SatisfiesCancellationAlong` and its
   specialization `Order.SatisfiesCancellation` on acts `S → O`, together with finiteness-free
   consequences (extensional indifference, reflexivity, transitivity, preference-relation
   structure, state-wise independence, and necessity under an additive real-valued utility).
2. **Scott–Kraft / BEH representation theorem**: rational and real-valued additive state-dependent
   utility representations (`Order.exists_rat_additiveUtility_along`,
   `Order.exists_additiveUtility_along_iff`,
   `Order.exists_additiveUtility_iff_total_and_cancellation`) for finite state and outcome spaces,
   proved via Fourier–Motzkin duality (`Matrix.exists_mulVec_le_iff_not_exists_dual`) over `ℚ`.
3. **Finite total-preorder well-order extensions and fiberwise pinning**: linear order refinements
   of finite preference relations with or without a pinned least element, well-orderedness and
   unique least elements of nonempty subsets, fiberwise-pinned product linear orders, and
   nontrivial separation witnesses on `Fin 2 → Fin 2`.

## Main declarations

- `Order.SatisfiesCancellationAlong`, `Order.SatisfiesCancellation`
- `Order.SatisfiesCancellationAlong.antisymmRel_of_eq`, `Order.SatisfiesCancellationAlong.refl`,
  `Order.SatisfiesCancellationAlong.trans`, `Order.SatisfiesCancellationAlong.isPreferenceRel`,
  `Order.SatisfiesCancellationAlong.independence`,
  `Order.SatisfiesCancellationAlong.of_additiveUtility`
- `Order.exists_rat_additiveUtility_along`, `Order.exists_additiveUtility_along_iff`,
  `Order.exists_additiveUtility_iff_total_and_cancellation`
- `Order.exists_isLinearOrder_refining`, `Order.exists_isLinearOrder_refining_with_least`,
  `Order.isWellOrder_of_isLinearOrder_finite`, `Order.existsUnique_least_of_isLinearOrder_finite`,
  `Order.exists_isLinearOrder_prod_fst_with_fiber_least`
- `Order.exists_total_satisfiesCancellation_and_additiveUtility`,
  `Order.exists_preferenceRel_not_satisfiesCancellation_and_no_additiveUtility`

## References

* Adam Bjorndahl, Joseph Y. Halpern, *Language-based Decisions*, arXiv:2106.11494 (2021) (source
  licensed under CC BY 4.0).
-/

namespace Order

section Cancellation

variable {A S O : Type*}

/-- The finite cancellation axiom along a state-outcome map $\varphi : A \to (S \to O)$: for every
$n \in \mathbb{N}$ and tuples $a, b : \mathrm{Fin}(n + 1) \to A$ whose state-wise outcome multisets
coincide at every state $s \in S$, if $R(a_i, b_i)$ holds for all $i < n$, then $R(b_n, a_n)$
holds. -/
@[expose] public def SatisfiesCancellationAlong (φ : A → S → O) (R : A → A → Prop) : Prop :=
  ∀ (n : ℕ) (a b : Fin (n + 1) → A),
    (∀ s : S, Multiset.ofList (List.ofFn fun i ↦ φ (a i) s) =
      Multiset.ofList (List.ofFn fun i ↦ φ (b i) s)) →
    (∀ i : Fin n, R (a i.castSucc) (b i.castSucc)) →
    R (b (Fin.last n)) (a (Fin.last n))

/-- Definitional equality expanding `Order.SatisfiesCancellationAlong`. -/
public lemma satisfiesCancellationAlong_def (φ : A → S → O) (R : A → A → Prop) :
    SatisfiesCancellationAlong φ R =
      ∀ (n : ℕ) (a b : Fin (n + 1) → A),
        (∀ s : S, Multiset.ofList (List.ofFn fun i ↦ φ (a i) s) =
          Multiset.ofList (List.ofFn fun i ↦ φ (b i) s)) →
        (∀ i : Fin n, R (a i.castSucc) (b i.castSucc)) →
        R (b (Fin.last n)) (a (Fin.last n)) :=
  rfl

/-- Characterization of `Order.SatisfiesCancellationAlong`. -/
public lemma satisfiesCancellationAlong_iff {φ : A → S → O} {R : A → A → Prop} :
    SatisfiesCancellationAlong φ R ↔
      ∀ (n : ℕ) (a b : Fin (n + 1) → A),
        (∀ s : S, Multiset.ofList (List.ofFn fun i ↦ φ (a i) s) =
          Multiset.ofList (List.ofFn fun i ↦ φ (b i) s)) →
        (∀ i : Fin n, R (a i.castSucc) (b i.castSucc)) →
        R (b (Fin.last n)) (a (Fin.last n)) :=
  Iff.rfl

/-- The finite cancellation axiom for a binary relation $R$ on acts $S \to O$, defined as
`Order.SatisfiesCancellationAlong id R`. -/
@[expose] public def SatisfiesCancellation (R : (S → O) → (S → O) → Prop) : Prop :=
  SatisfiesCancellationAlong id R

/-- Definitional equality identifying `Order.SatisfiesCancellation R` with
`Order.SatisfiesCancellationAlong id R`. -/
public lemma satisfiesCancellation_def (R : (S → O) → (S → O) → Prop) :
    SatisfiesCancellation R = SatisfiesCancellationAlong id R :=
  rfl

/-- Characterization of `Order.SatisfiesCancellation`. -/
public lemma satisfiesCancellation_iff {R : (S → O) → (S → O) → Prop} :
    SatisfiesCancellation R ↔
      ∀ (n : ℕ) (a b : Fin (n + 1) → S → O),
        (∀ s : S, Multiset.ofList (List.ofFn fun i ↦ a i s) =
          Multiset.ofList (List.ofFn fun i ↦ b i s)) →
        (∀ i : Fin n, R (a i.castSucc) (b i.castSucc)) →
        R (b (Fin.last n)) (a (Fin.last n)) :=
  Iff.rfl

/-- Under cancellation along $\varphi$, alternatives with identical state-outcome profiles are
indifferent under $R$. -/
public theorem SatisfiesCancellationAlong.antisymmRel_of_eq {φ : A → S → O} {R : A → A → Prop}
    (h : SatisfiesCancellationAlong φ R) {α β : A} (hφ : φ α = φ β) :
    AntisymmRel R α β := by
  have hrel : ∀ x y : A, φ x = φ y → R y x := fun x y hxy ↦
    h 0 (fun _ ↦ x) (fun _ ↦ y) (fun s ↦ by simp [congrFun hxy s]) (fun i ↦ Fin.elim0 i)
  exact ⟨hrel β α hφ.symm, hrel α β hφ⟩

/-- Cancellation along $\varphi$ implies reflexivity of $R$. -/
public theorem SatisfiesCancellationAlong.refl {φ : A → S → O} {R : A → A → Prop}
    (h : SatisfiesCancellationAlong φ R) (α : A) : R α α :=
  (h.antisymmRel_of_eq rfl).1

/-- Cancellation along $\varphi$ implies transitivity of $R$. -/
public theorem SatisfiesCancellationAlong.trans {φ : A → S → O} {R : A → A → Prop}
    (h : SatisfiesCancellationAlong φ R) {α β γ : A} (hαβ : R α β) (hβγ : R β γ) :
    R α γ := by
  have hmulti : ∀ s : S,
      Multiset.ofList (List.ofFn fun i : Fin 3 ↦ φ (![α, β, γ] i) s) =
        Multiset.ofList (List.ofFn fun i : Fin 3 ↦ φ (![β, γ, α] i) s) := fun s ↦ by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Multiset.coe_eq_coe]
    exact List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.swap _ _ _))
  have hprev : ∀ i : Fin 2, R (![α, β, γ] i.castSucc) (![β, γ, α] i.castSucc) := fun i ↦ by
    fin_cases i
    · exact hαβ
    · exact hβγ
  exact h 2 ![α, β, γ] ![β, γ, α] hmulti hprev

/-- A complete relation satisfying cancellation along $\varphi$ is a preference relation. -/
public theorem SatisfiesCancellationAlong.isPreferenceRel {φ : A → S → O} {R : A → A → Prop}
    (h : SatisfiesCancellationAlong φ R) (htot : ∀ α β : A, R α β ∨ R β α) :
    IsPreferenceRel R :=
  ⟨htot, fun _ _ _ ↦ h.trans⟩

/-- State-wise independence (sure-thing principle) from cancellation along $\varphi$: if two pairs
$(\alpha_1, \beta_1)$ and $(\alpha_2, \beta_2)$ agree pointwise on an event $p$ while each pair is
internally equal off $p$, then $R(\alpha_1, \beta_1) \iff R(\alpha_2, \beta_2)$. -/
public theorem SatisfiesCancellationAlong.independence {φ : A → S → O} {R : A → A → Prop}
    (h : SatisfiesCancellationAlong φ R) {α₁ β₁ α₂ β₂ : A} {p : S → Prop}
    (hagree : ∀ s : S, p s → φ α₁ s = φ α₂ s ∧ φ β₁ s = φ β₂ s)
    (heq : ∀ s : S, ¬ p s → φ α₁ s = φ β₁ s ∧ φ α₂ s = φ β₂ s) :
    R α₁ β₁ ↔ R α₂ β₂ := by
  have hmp : ∀ {x₁ y₁ x₂ y₂ : A},
      (∀ s : S, p s → φ x₁ s = φ x₂ s ∧ φ y₁ s = φ y₂ s) →
      (∀ s : S, ¬ p s → φ x₁ s = φ y₁ s ∧ φ x₂ s = φ y₂ s) →
      R x₁ y₁ → R x₂ y₂ := fun {x₁ y₁ x₂ y₂} hag hne hxy ↦ by
    have hmulti : ∀ s : S,
        Multiset.ofList (List.ofFn fun i : Fin 2 ↦ φ (![x₁, y₂] i) s) =
          Multiset.ofList (List.ofFn fun i : Fin 2 ↦ φ (![y₁, x₂] i) s) := fun s ↦ by
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Multiset.coe_eq_coe]
      by_cases hs : p s
      · obtain ⟨h1, h2⟩ := hag s hs
        rw [h1, h2]
        exact List.Perm.swap _ _ _
      · obtain ⟨h1, h2⟩ := hne s hs
        rw [h1, h2]
    have hprev : ∀ i : Fin 1, R (![x₁, y₂] i.castSucc) (![y₁, x₂] i.castSucc) := fun i ↦ by
      fin_cases i
      exact hxy
    exact h 1 ![x₁, y₂] ![y₁, x₂] hmulti hprev
  exact ⟨hmp hagree heq,
    hmp (fun s hs ↦ ⟨(hagree s hs).1.symm, (hagree s hs).2.symm⟩)
      (fun s hs ↦ ⟨(heq s hs).2, (heq s hs).1⟩)⟩

/-- Any binary relation represented by an additive state-dependent real-valued utility on a finite
state space $S$ is complete and satisfies cancellation along $\varphi$. -/
public theorem SatisfiesCancellationAlong.of_additiveUtility [Fintype S] {φ : A → S → O}
    {R : A → A → Prop} {u : S → O → ℝ}
    (hu : ∀ α β : A, R α β ↔ ∑ s : S, u s (φ α s) ≥ ∑ s : S, u s (φ β s)) :
    (∀ α β : A, R α β ∨ R β α) ∧ SatisfiesCancellationAlong φ R := by
  refine ⟨fun α β ↦ ?_, fun n a b hmulti hprev ↦ ?_⟩
  · rw [hu α β, hu β α]
    exact le_total _ _
  · have hsum_s : ∀ s : S,
        ∑ i : Fin (n + 1), u s (φ (a i) s) = ∑ i : Fin (n + 1), u s (φ (b i) s) := fun s ↦ by
      have hmap := congrArg (fun m : Multiset O ↦ (m.map (u s)).sum) (hmulti s)
      simpa only [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, Function.comp_def,
        List.sum_ofFn] using hmap
    have htot_sum :
        ∑ i : Fin (n + 1), ∑ s : S, u s (φ (a i) s) =
          ∑ i : Fin (n + 1), ∑ s : S, u s (φ (b i) s) := by
      calc
        ∑ i : Fin (n + 1), ∑ s : S, u s (φ (a i) s)
            = ∑ s : S, ∑ i : Fin (n + 1), u s (φ (a i) s) := Finset.sum_comm
        _ = ∑ s : S, ∑ i : Fin (n + 1), u s (φ (b i) s) :=
            Finset.sum_congr rfl fun s _ ↦ hsum_s s
        _ = ∑ i : Fin (n + 1), ∑ s : S, u s (φ (b i) s) := Finset.sum_comm
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at htot_sum
    have hle :
        ∑ i : Fin n, ∑ s : S, u s (φ (b i.castSucc) s) ≤
          ∑ i : Fin n, ∑ s : S, u s (φ (a i.castSucc) s) :=
      Finset.sum_le_sum fun i _ ↦ (hu _ _).mp (hprev i)
    rw [hu]
    linarith

end Cancellation

section AdditiveUtilityRepresentation

open scoped Matrix

private lemma list_count_map_flatMap_replicate {ι α β : Type*} [DecidableEq β]
    (l : List ι) (k : ι → ℕ) (f : ι → α) (g : α → β) (y : β) :
    ((l.flatMap fun r ↦ List.replicate (k r) (f r)).map g).count y =
      (l.map fun r ↦ if g (f r) = y then k r else 0).sum := by
  induction l with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.map_append, List.count_append, List.map_replicate,
      List.count_replicate, List.map_cons, List.sum_cons, ih, beq_iff_eq]

private lemma multiset_count_lastCases_flatMap {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] (k : ι → ℕ) (r₀ : ι) (hk₀ : 0 < k r₀) (f : ι → α) (g : α → β) (y : β) :
    let k' : ι → ℕ := Function.update k r₀ (k r₀ - 1)
    let L : List α := (Finset.univ : Finset ι).toList.flatMap fun r ↦ List.replicate (k' r) (f r)
    let x : Fin (L.length + 1) → α := Fin.lastCases (f r₀) fun j : Fin L.length ↦ L[j.val]
    Multiset.count y (Multiset.ofList (List.ofFn fun i ↦ g (x i))) =
      ∑ r : ι, if g (f r) = y then k r else 0 := by
  intro k' L x
  have hk'_add : ∀ r : ι, k' r + (if r = r₀ then 1 else 0) = k r := fun r ↦ by
    by_cases hr : r = r₀
    · subst hr
      simp only [k', Function.update_self, ↓reduceIte]
      exact Nat.sub_add_cancel hk₀
    · simp [k', hr]
  rw [Multiset.coe_count, List.ofFn_succ', List.concat_eq_append, List.count_append,
    List.count_singleton]
  have hmap : List.ofFn (fun j : Fin L.length ↦ g (x j.castSucc)) = L.map g := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
    simp [x]
  rw [hmap, list_count_map_flatMap_replicate]
  have hsum_toList :
      ((Finset.univ : Finset ι).toList.map fun r ↦ if g (f r) = y then k' r else 0).sum =
        ∑ r : ι, if g (f r) = y then k' r else 0 := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsum_toList]
  have hlast : x (Fin.last L.length) = f r₀ := Fin.lastCases_last
  simp only [hlast, beq_iff_eq]
  have hsingle : (if g (f r₀) = y then 1 else 0) =
      ∑ r : ι, if g (f r) = y then (if r = r₀ then 1 else 0) else 0 := by
    rw [Finset.sum_eq_single r₀]
    · simp
    · intro r _ hr
      simp [hr]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hg : g (f r) = y
  · simp only [hg, ↓reduceIte]
    exact hk'_add r
  · simp only [hg, ↓reduceIte, add_zero]

/-- **Scott–Kraft / Blume–Easley–Halpern rational additive utility representation theorem**:
if $S$ and $O$ are finite and $R$ is complete and satisfies cancellation along $\varphi : A \to
(S \to O)$, then there exists a rational-valued state-dependent utility $u : S \to O \to
\mathbb{Q}$ representing $R$ additively across states. -/
public theorem exists_rat_additiveUtility_along {A S O : Type*} [Fintype S] [Finite O]
    {φ : A → S → O} {R : A → A → Prop}
    (htot : ∀ α β : A, R α β ∨ R β α) (hcanc : SatisfiesCancellationAlong φ R) :
    ∃ u : S → O → ℚ, ∀ α β : A, R α β ↔ ∑ s : S, u s (φ α s) ≥ ∑ s : S, u s (φ β s) := by
  classical
  have : Fintype O := Fintype.ofFinite O
  let hpref : IsPreferenceRel R := hcanc.isPreferenceRel htot
  let I : Type _ := Set.range φ
  let rep : I → A := fun x ↦ Classical.choose x.property
  have hrep : ∀ x : I, φ (rep x) = x.val := fun x ↦ Classical.choose_spec x.property
  let R' : I → I → Prop := fun x y ↦ R (rep x) (rep y)
  have hR_iff : ∀ α β : A, R α β ↔ R' ⟨φ α, α, rfl⟩ ⟨φ β, β, rfl⟩ := fun α β ↦ by
    have hα : AntisymmRel R (rep ⟨φ α, α, rfl⟩) α := hcanc.antisymmRel_of_eq (hrep ⟨φ α, α, rfl⟩)
    have hβ : AntisymmRel R (rep ⟨φ β, β, rfl⟩) β := hcanc.antisymmRel_of_eq (hrep ⟨φ β, β, rfl⟩)
    exact ⟨fun h ↦ hpref.trans (hpref.trans hα.1 h) hβ.2,
      fun h ↦ hpref.trans (hpref.trans hα.2 h) hβ.1⟩
  let PStrict : Type _ := {p : I × I // StrictPart R' p.1 p.2}
  let PWeak : Type _ := {p : I × I // R' p.1 p.2}
  let MIdx : Type _ := PStrict ⊕ PWeak
  let pair : MIdx → I × I := Sum.elim Subtype.val Subtype.val
  have hpair : ∀ r : MIdx, R' (pair r).1 (pair r).2 := fun r ↦ by
    cases r with
    | inl p => exact p.property.1
    | inr p => exact p.property
  let D : Matrix MIdx (S × O) ℚ := Matrix.of fun r so ↦
    (if (pair r).2.val so.1 = so.2 then (1 : ℚ) else 0) -
      (if (pair r).1.val so.1 = so.2 then (1 : ℚ) else 0)
  let d : MIdx → ℚ := Sum.elim (fun _ ↦ (-1 : ℚ)) (fun _ ↦ (0 : ℚ))
  have hmulVec : ∀ (v : S × O → ℚ) (r : MIdx),
      (D *ᵥ v) r = (∑ s : S, v (s, (pair r).2.val s)) - (∑ s : S, v (s, (pair r).1.val s)) := by
    intro v r
    simp only [D, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul,
      Fintype.sum_prod_type, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hfeas : ∃ v : S × O → ℚ, D *ᵥ v ≤ d := by
    rw [Matrix.exists_mulVec_le_iff_not_exists_dual]
    rintro ⟨w, hw, hDw, hwd⟩
    have hwd_eq : w ⬝ᵥ d = - ∑ p : PStrict, w (Sum.inl p) := by
      change (∑ r : PStrict ⊕ PWeak, w r * d r) = - ∑ p : PStrict, w (Sum.inl p)
      simp [d, Fintype.sum_sum_type, Finset.sum_neg_distrib]
    have hsum_pos : 0 < ∑ p : PStrict, w (Sum.inl p) := by linarith
    have hex_pos : ∃ p₀ : PStrict, 0 < w (Sum.inl p₀) := by
      by_contra hnone
      push Not at hnone
      have hle0 : ∑ p : PStrict, w (Sum.inl p) ≤ 0 :=
        Finset.sum_nonpos fun p _ ↦ hnone p
      linarith
    obtain ⟨p₀, hp₀_pos⟩ := hex_pos
    let M : ℕ := ∏ r : MIdx, (w r).den
    have hM_pos : 0 < M := Finset.prod_pos fun r _ ↦ Rat.den_pos (w r)
    let k : MIdx → ℕ := fun r ↦ (w r).num.toNat * (M / (w r).den)
    have hk_cast : ∀ r : MIdx, (k r : ℚ) = w r * (M : ℚ) := fun r ↦ by
      have hnum : ((w r).num.toNat : ℚ) = ((w r).num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hw r))
      have hdvd : (w r).den ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
      have hdiv : ((M / (w r).den : ℕ) : ℚ) * ((w r).den : ℚ) = (M : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden_ne : ((w r).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos (w r)).ne'
      have hnum_eq : w r * ((w r).den : ℚ) = ((w r).num : ℚ) := by
        calc
          w r * ((w r).den : ℚ) = (((w r).num : ℚ) / ((w r).den : ℚ)) * ((w r).den : ℚ) :=
            congrArg (· * ((w r).den : ℚ)) (Rat.num_div_den (w r)).symm
          _ = ((w r).num : ℚ) := div_mul_cancel₀ _ hden_ne
      calc
        (k r : ℚ) = ((w r).num.toNat : ℚ) * ((M / (w r).den : ℕ) : ℚ) := by simp [k]
        _ = ((w r).num : ℚ) * ((M / (w r).den : ℕ) : ℚ) := by rw [hnum]
        _ = (w r * ((w r).den : ℚ)) * ((M / (w r).den : ℕ) : ℚ) := by rw [hnum_eq]
        _ = w r * (((M / (w r).den : ℕ) : ℚ) * ((w r).den : ℚ)) := by ring
        _ = w r * (M : ℚ) := by rw [hdiv]
    have hk_p₀_pos : 0 < k (Sum.inl p₀) := by
      have hq : (0 : ℚ) < (k (Sum.inl p₀) : ℚ) := by
        rw [hk_cast]
        exact mul_pos hp₀_pos (Nat.cast_pos.mpr hM_pos)
      exact Nat.cast_pos.mp hq
    have hk_bal : ∀ (s : S) (o : O),
        (∑ r : MIdx, if (pair r).1.val s = o then k r else 0) =
          ∑ r : MIdx, if (pair r).2.val s = o then k r else 0 := fun s o ↦ by
      have hcol : (Dᵀ *ᵥ w) (s, o) = 0 := congrFun hDw (s, o)
      have hmul0 : (∑ r : MIdx, D r (s, o) * (w r * (M : ℚ))) = 0 := by
        have h1 : (∑ r : MIdx, D r (s, o) * w r) = 0 := by
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hcol
        calc
          ∑ r : MIdx, D r (s, o) * (w r * (M : ℚ)) =
              (∑ r : MIdx, D r (s, o) * w r) * (M : ℚ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          _ = 0 := by rw [h1, zero_mul]
      have hq :
          (∑ r : MIdx, if (pair r).2.val s = o then (k r : ℚ) else 0) -
            (∑ r : MIdx, if (pair r).1.val s = o then (k r : ℚ) else 0) = 0 := by
        simpa only [D, Matrix.of_apply, ← hk_cast, sub_mul, ite_mul, one_mul, zero_mul,
          Finset.sum_sub_distrib] using hmul0
      have hq_eq :
          ((∑ r : MIdx, if (pair r).1.val s = o then k r else 0 : ℕ) : ℚ) =
            ((∑ r : MIdx, if (pair r).2.val s = o then k r else 0 : ℕ) : ℚ) := by
        push_cast
        exact (sub_eq_zero.mp hq).symm
      exact Nat.cast_injective hq_eq
    let k' : MIdx → ℕ := Function.update k (Sum.inl p₀) (k (Sum.inl p₀) - 1)
    let L : List (A × A) := (Finset.univ : Finset MIdx).toList.flatMap
      fun r ↦ List.replicate (k' r) (rep (pair r).1, rep (pair r).2)
    let n : ℕ := L.length
    let ab : Fin (n + 1) → A × A :=
      Fin.lastCases (rep (pair (Sum.inl p₀)).1, rep (pair (Sum.inl p₀)).2) fun j : Fin n ↦ L[j.val]
    let a : Fin (n + 1) → A := fun i ↦ (ab i).1
    let b : Fin (n + 1) → A := fun i ↦ (ab i).2
    have hprev : ∀ j : Fin n, R (a j.castSucc) (b j.castSucc) := fun j ↦ by
      simp only [a, b, ab, Fin.lastCases_castSucc]
      have hmem : L[j.val] ∈ L := List.getElem_mem j.isLt
      simp only [L, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
        List.mem_replicate] at hmem
      obtain ⟨r, _, hreq⟩ := hmem
      rw [hreq]
      exact hpair r
    have hmulti : ∀ s : S,
        Multiset.ofList (List.ofFn fun i ↦ φ (a i) s) =
          Multiset.ofList (List.ofFn fun i ↦ φ (b i) s) := fun s ↦ by
      ext o
      have hca := multiset_count_lastCases_flatMap k (Sum.inl p₀) hk_p₀_pos
        (fun r ↦ (rep (pair r).1, rep (pair r).2)) (fun q ↦ φ q.1 s) o
      have hcb := multiset_count_lastCases_flatMap k (Sum.inl p₀) hk_p₀_pos
        (fun r ↦ (rep (pair r).1, rep (pair r).2)) (fun q ↦ φ q.2 s) o
      simp only [hrep] at hca hcb
      change Multiset.count o (Multiset.ofList (List.ofFn fun i ↦ φ (ab i).1 s)) =
        Multiset.count o (Multiset.ofList (List.ofFn fun i ↦ φ (ab i).2 s))
      rw [hca, hcb, hk_bal s o]
    have hconcl : R (b (Fin.last n)) (a (Fin.last n)) := hcanc n a b hmulti hprev
    simp only [a, b, ab, pair, Sum.elim_inl, Fin.lastCases_last] at hconcl
    exact p₀.property.2 hconcl
  obtain ⟨v, hv⟩ := hfeas
  refine ⟨fun s o ↦ v (s, o), fun α β ↦ ?_⟩
  rw [hR_iff α β]
  let x : I := ⟨φ α, α, rfl⟩
  let y : I := ⟨φ β, β, rfl⟩
  constructor
  · intro hxy
    have hrow := hv (Sum.inr ⟨(x, y), hxy⟩)
    rw [hmulVec] at hrow
    simp only [d, Sum.elim_inr, pair, x, y] at hrow
    exact sub_nonpos.mp hrow
  · intro hge
    by_contra hnxy
    have hyx : R' y x := (htot (rep x) (rep y)).resolve_left hnxy
    have hrow := hv (Sum.inl ⟨(y, x), ⟨hyx, hnxy⟩⟩)
    rw [hmulVec] at hrow
    simp only [d, Sum.elim_inl, pair, x, y] at hrow
    have h0 : (0 : ℚ) ≤ (∑ s : S, v (s, φ α s)) - ∑ s : S, v (s, φ β s) := sub_nonneg.mpr hge
    linarith

/-- **Scott–Kraft / Blume–Easley–Halpern additive state-dependent utility representation theorem
along a map**: for finite $S$ and $O$, a binary relation $R$ on $A$ admits an additive
state-dependent real-valued utility representation along $\varphi : A \to (S \to O)$ if and only if
$R$ is complete and satisfies finite cancellation along $\varphi$. -/
public theorem exists_additiveUtility_along_iff {A S O : Type*} [Fintype S] [Finite O]
    (φ : A → S → O) (R : A → A → Prop) :
    (∃ u : S → O → ℝ, ∀ α β : A,
      R α β ↔ ∑ s : S, u s (φ α s) ≥ ∑ s : S, u s (φ β s)) ↔
    (∀ α β : A, R α β ∨ R β α) ∧ SatisfiesCancellationAlong φ R := by
  constructor
  · rintro ⟨u, hu⟩
    exact SatisfiesCancellationAlong.of_additiveUtility hu
  · rintro ⟨htot, hcanc⟩
    obtain ⟨q, hq⟩ := exists_rat_additiveUtility_along htot hcanc
    refine ⟨fun s o ↦ (q s o : ℝ), fun α β ↦ ?_⟩
    rw [hq α β]
    change (∑ s : S, q s (φ β s) ≤ ∑ s : S, q s (φ α s)) ↔
      (∑ s : S, (q s (φ β s) : ℝ) ≤ ∑ s : S, (q s (φ α s) : ℝ))
    norm_cast

/-- **Scott–Kraft / Blume–Easley–Halpern additive state-dependent utility representation theorem
on acts**: for finite $S$ and $O$, a binary relation $R$ on $S \to O$ admits an additive
state-dependent real-valued utility representation if and only if $R$ is complete and satisfies
finite cancellation. -/
public theorem exists_additiveUtility_iff_total_and_cancellation {S O : Type*}
    [Fintype S] [Finite O] (R : (S → O) → (S → O) → Prop) :
    (∃ u : S → O → ℝ, ∀ f g : S → O,
      R f g ↔ ∑ s : S, u s (f s) ≥ ∑ s : S, u s (g s)) ↔
    (∀ f g : S → O, R f g ∨ R g f) ∧ SatisfiesCancellation R :=
  exists_additiveUtility_along_iff id R

end AdditiveUtilityRepresentation

section FinitePreorderExtensions

private def pinLeastRel {β : Type*} {n : ℕ} (e : β ≃ Fin n) (b₀ : β) (x y : β) : Prop :=
  x = b₀ ∨ (y ≠ b₀ ∧ e x ≤ e y)

private lemma isLinearOrder_pinLeastRel {β : Type*} {n : ℕ} (e : β ≃ Fin n) (b₀ : β) :
    IsLinearOrder β (pinLeastRel e b₀) where
  refl x := by
    by_cases hx : x = b₀
    · exact Or.inl hx
    · exact Or.inr ⟨hx, le_rfl⟩
  trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨hy, h₁⟩
    · exact Or.inl rfl
    · rcases hyz with hy0 | ⟨hz, h₂⟩
      · exact False.elim (hy hy0)
      · exact Or.inr ⟨hz, h₁.trans h₂⟩
  antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨hy, h₁⟩
    · rcases hyx with rfl | ⟨hx, _⟩
      · rfl
      · exact False.elim (hx rfl)
    · rcases hyx with rfl | ⟨_, h₂⟩
      · exact False.elim (hy rfl)
      · exact e.injective (le_antisymm h₁ h₂)
  total x y := by
    by_cases hx : x = b₀
    · exact Or.inl (Or.inl hx)
    · by_cases hy : y = b₀
      · exact Or.inr (Or.inl hy)
      · exact (le_total (e x) (e y)).elim
          (fun h ↦ Or.inl (Or.inr ⟨hy, h⟩))
          (fun h ↦ Or.inr (Or.inr ⟨hx, h⟩))

private lemma pinLeastRel_least {β : Type*} {n : ℕ} (e : β ≃ Fin n) (b₀ y : β) :
    pinLeastRel e b₀ b₀ y :=
  Or.inl rfl

/-- Every preference relation (total preorder) on a finite type admits a refining linear order that
preserves its strict part. -/
public theorem exists_isLinearOrder_refining {α : Type*} [Finite α] {r : α → α → Prop}
    (hr : IsPreferenceRel r) :
    ∃ s : α → α → Prop, IsLinearOrder α s ∧
      (∀ x y : α, s x y → r x y) ∧
      (∀ x y : α, StrictPart r x y → StrictPart s x y) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let t : α → α → Prop := fun x y ↦ e x ≤ e y
  refine ⟨RefinedRel r t, ?_, fun x y h ↦ h.elim And.left fun he ↦ he.1.1,
    fun x y h ↦ strictPart_refinedRel_iff.mpr (Or.inl h)⟩
  exact
    { refl := RefinedRel.refl hr.refl fun _ ↦ le_rfl
      trans := fun _ _ _ ↦ RefinedRel.trans (r₁ := r) (r₂ := t)
        (fun _ _ _ h₁ h₂ ↦ hr.trans h₁ h₂) (fun _ _ _ h₁ h₂ ↦ le_trans h₁ h₂)
      antisymm := fun _ _ ↦
        RefinedRel.antisymm_right fun _ _ h₁ h₂ ↦ e.injective (le_antisymm h₁ h₂)
      total := RefinedRel.total hr.complete fun x y ↦ le_total (e x) (e y) }

/-- Every preference relation (total preorder) on a finite type with a least element $x_0$ admits a
refining linear order preserving its strict part for which $x_0$ remains the least element. -/
public theorem exists_isLinearOrder_refining_with_least {α : Type*} [Finite α] {r : α → α → Prop}
    (hr : IsPreferenceRel r) (x₀ : α) (hx₀ : ∀ y : α, r x₀ y) :
    ∃ s : α → α → Prop, IsLinearOrder α s ∧
      (∀ x y : α, s x y → r x y) ∧
      (∀ x y : α, StrictPart r x y → StrictPart s x y) ∧
      (∀ y : α, s x₀ y) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let t : α → α → Prop := pinLeastRel e x₀
  have ht : IsLinearOrder α t := isLinearOrder_pinLeastRel e x₀
  refine ⟨RefinedRel r t, ?_, fun x y h ↦ h.elim And.left fun he ↦ he.1.1,
    fun x y h ↦ strictPart_refinedRel_iff.mpr (Or.inl h), fun y ↦ ?_⟩
  · exact
      { refl := RefinedRel.refl hr.refl ht.refl
        trans := fun _ _ _ ↦ RefinedRel.trans (r₁ := r) (r₂ := t)
          (fun _ _ _ h₁ h₂ ↦ hr.trans h₁ h₂) ht.trans
        antisymm := fun _ _ ↦ RefinedRel.antisymm_right ht.antisymm
        total := RefinedRel.total hr.complete ht.total }
  · rcases strictPart_or_antisymmRel_of_rel (hx₀ y) with hs | he
    · exact Or.inl hs
    · exact Or.inr ⟨he, pinLeastRel_least e x₀ y⟩

/-- The strict part of any linear order on a finite type is a well-order. -/
public theorem isWellOrder_of_isLinearOrder_finite {α : Type*} [Finite α] {s : α → α → Prop}
    (hs : IsLinearOrder α s) : IsWellOrder α (StrictPart s) := by
  have : IsLinearOrder α s := hs
  have hwf : WellFounded (StrictPart s) := Finite.wellFounded_of_trans_of_irrefl (StrictPart s)
  exact
    { trichotomous := fun x y hnxy hnyx ↦
        hs.antisymm x y (not_strictPart_iff.mp hnyx) (not_strictPart_iff.mp hnxy)
      wf := hwf }

/-- Every nonempty subset of a finite type equipped with a linear order has a unique least
element. -/
public theorem existsUnique_least_of_isLinearOrder_finite {α : Type*} [Finite α]
    {s : α → α → Prop} (hs : IsLinearOrder α s) {T : Set α} (hT : T.Nonempty) :
    ∃! m : α, m ∈ T ∧ ∀ y ∈ T, s m y := by
  have : IsLinearOrder α s := hs
  have hwo : IsWellOrder α (StrictPart s) := isWellOrder_of_isLinearOrder_finite hs
  obtain ⟨m, hmT, hmmin⟩ := hwo.wf.has_min T hT
  refine ⟨m, ⟨hmT, fun y hy ↦ not_strictPart_iff.mp (hmmin y hy)⟩, fun m' ⟨hm'T, hm'le⟩ ↦ ?_⟩
  exact hs.antisymm m' m (hm'le m hmT) (not_strictPart_iff.mp (hmmin m' hm'T))

/-- Given a linear order $r$ on a type $\alpha$ and a distinguished element $b_0$ of a finite type
$\beta$, there exists a linear order $s$ on $\alpha \times \beta$ respecting $r$ on the first
coordinate (both weakly and strictly) such that $(a, b_0)$ is least in every fiber $\{a\} \times
\beta$. -/
public theorem exists_isLinearOrder_prod_fst_with_fiber_least {α β : Type*} [Finite β]
    {r : α → α → Prop} (hr : IsLinearOrder α r) (b₀ : β) :
    ∃ s : (α × β) → (α × β) → Prop, IsLinearOrder (α × β) s ∧
      (∀ p q : α × β, s p q → r p.1 q.1) ∧
      (∀ p q : α × β, StrictPart r p.1 q.1 → StrictPart s p q) ∧
      (∀ (a : α) (b : β), s (a, b₀) (a, b)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  let r₁ : (α × β) → (α × β) → Prop := fun p q ↦ r p.1 q.1
  let tβ : β → β → Prop := pinLeastRel e b₀
  have htβ : IsLinearOrder β tβ := isLinearOrder_pinLeastRel e b₀
  let r₂ : (α × β) → (α × β) → Prop := fun p q ↦ tβ p.2 q.2
  refine ⟨RefinedRel r₁ r₂, ?_, fun p q h ↦ h.elim And.left fun he ↦ he.1.1,
    fun p q h ↦ strictPart_refinedRel_iff.mpr (Or.inl h),
    fun a b ↦ Or.inr ⟨⟨hr.refl a, hr.refl a⟩, pinLeastRel_least e b₀ b⟩⟩
  exact
    { refl := RefinedRel.refl (fun p ↦ hr.refl p.1) (fun p ↦ htβ.refl p.2)
      trans := fun _ _ _ ↦ RefinedRel.trans (r₁ := r₁) (r₂ := r₂)
        (fun _ _ _ h₁ h₂ ↦ hr.trans _ _ _ h₁ h₂)
        (fun _ _ _ h₁ h₂ ↦ htβ.trans _ _ _ h₁ h₂)
      antisymm := fun _ _ ↦ RefinedRel.antisymm_of_antisymmRel fun p q h₁ h₂ ↦
        Prod.ext (hr.antisymm p.1 q.1 h₁.1 h₁.2) (htβ.antisymm p.2 q.2 h₂.1 h₂.2)
      total := RefinedRel.total (fun p q ↦ hr.total p.1 q.1) (fun p q ↦ htβ.total p.2 q.2) }

end FinitePreorderExtensions

section SeparationWitnesses

/-- Positive witness on `Fin 2 → Fin 2`: there exists a nontrivial complete preference relation
satisfying finite cancellation and represented by an explicit additive state-dependent utility,
exhibiting both strict preference and nontrivial indifference between distinct acts. -/
public theorem exists_total_satisfiesCancellation_and_additiveUtility :
    ∃ (R : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → Prop) (u : Fin 2 → Fin 2 → ℝ),
      (∀ f g, R f g ∨ R g f) ∧ SatisfiesCancellation R ∧
      (∀ f g, R f g ↔ ∑ s : Fin 2, u s (f s) ≥ ∑ s : Fin 2, u s (g s)) ∧
      (∃ f g, StrictPart R f g) ∧
      (∃ f g, f ≠ g ∧ AntisymmRel R f g) := by
  let u : Fin 2 → Fin 2 → ℝ := fun _ o ↦ (o.val : ℝ)
  let R : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → Prop :=
    fun f g ↦ ∑ s : Fin 2, u s (f s) ≥ ∑ s : Fin 2, u s (g s)
  have hrep : ∀ f g, R f g ↔ ∑ s : Fin 2, u s (f s) ≥ ∑ s : Fin 2, u s (g s) :=
    fun _ _ ↦ Iff.rfl
  obtain ⟨htot, hcanc⟩ := SatisfiesCancellationAlong.of_additiveUtility (φ := id) hrep
  refine ⟨R, u, htot, hcanc, hrep, ?_, ?_⟩
  · refine ⟨![1, 1], ![0, 0], ?_, ?_⟩
    · simp only [R, u, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero]
      norm_num
    · simp only [R, u, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero]
      norm_num
  · refine ⟨![1, 0], ![0, 1], ?_, ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      simp only [Fin.isValue, Matrix.cons_val_zero] at h0
      exact one_ne_zero h0
    · simp only [R, u, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero]
      norm_num
    · simp only [R, u, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero]
      norm_num

/-- Negative witness on `Fin 2 → Fin 2`: there exists a complete transitive preference relation
(perfect complements across the two states) that violates finite cancellation and therefore admits
no additive state-dependent real-valued utility representation. -/
public theorem exists_preferenceRel_not_satisfiesCancellation_and_no_additiveUtility :
    ∃ R : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → Prop,
      IsPreferenceRel R ∧ ¬ SatisfiesCancellation R ∧
      ¬ ∃ u : Fin 2 → Fin 2 → ℝ, ∀ f g,
        R f g ↔ ∑ s : Fin 2, u s (f s) ≥ ∑ s : Fin 2, u s (g s) := by
  let score : (Fin 2 → Fin 2) → ℕ := fun f ↦ if f 0 = 1 ∧ f 1 = 1 then 1 else 0
  let R : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → Prop := fun f g ↦ score g ≤ score f
  have hpref : IsPreferenceRel R :=
    ⟨fun f g ↦ le_total (score g) (score f), fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have hnotcanc : ¬ SatisfiesCancellation R := by
    intro hcanc
    let a : Fin 2 → Fin 2 → Fin 2 := ![![0, 0], ![1, 1]]
    let b : Fin 2 → Fin 2 → Fin 2 := ![![0, 1], ![1, 0]]
    have hmulti : ∀ s : Fin 2,
        Multiset.ofList (List.ofFn fun i : Fin 2 ↦ a i s) =
          Multiset.ofList (List.ofFn fun i : Fin 2 ↦ b i s) := fun s ↦ by
      fin_cases s
      · simp only [a, b, List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.zero_eta,
          Matrix.cons_val_zero, Matrix.cons_val_succ]
      · simp only [a, b, List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.mk_one,
          Matrix.cons_val_zero, Matrix.cons_val_succ, Multiset.coe_eq_coe]
        exact List.Perm.swap _ _ _
    have hprev : ∀ i : Fin 1, R (a i.castSucc) (b i.castSucc) := fun i ↦ by
      fin_cases i
      change score ![0, 1] ≤ score ![0, 0]
      simp [score]
    have hconcl : R (b (Fin.last 1)) (a (Fin.last 1)) := hcanc 1 a b hmulti hprev
    change score ![1, 1] ≤ score ![1, 0] at hconcl
    simp [score] at hconcl
  refine ⟨R, hpref, hnotcanc, fun hrep ↦ ?_⟩
  exact hnotcanc ((exists_additiveUtility_iff_total_and_cancellation R).mp hrep).2

end SeparationWitnesses

end Order
