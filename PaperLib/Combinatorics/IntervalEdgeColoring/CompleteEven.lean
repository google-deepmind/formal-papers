module

public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic

/-!
# Paired-Spectrum Interval Edge Colorings of Even Complete Graphs

Petrosyan's paired-spectrum interval `(3n - 2)`-coloring theorem for complete graphs of even order
`K_{2n}` (`completeGraph W` with `Fintype.card W = 2 * n`, `0 < n`), together with exact minimum
span `w(K_{2n}) = 2n - 1`, lower bound `3n - 2 ≤ W(K_{2n})` on the maximum span, and concrete
evaluations on `Fin 2` and `Fin 4` (including `W(K₄) = 4`).

Starting from the classical round-robin `1`-factorization on `Option (ZMod (2 * m + 1))`
(`n = m + 1`), the construction partitions the `2m + 2` vertices into `m + 1` twin pairs along the
nested subsets `A_c = {∞} ∪ {0, …, 2c - 2}` (`1 ≤ c ≤ m`) and shifts every complement matching edge
outside `A_c` in round `c - 1` from color `c` to color `c + 2m + 1`. Each twin pair `(i, false)`,
`(i, true)` (`i : Fin n`) then realizes the exact contiguous spectrum `[i + 1, i + 2n - 1]`.

## Main declarations

- `SimpleGraph.exists_twinEquiv_isNormalizedIntervalEdgeColoring_completeGraph_even`:
  explicit twin-bijection form of Petrosyan's theorem on `completeGraph W` (`|W| = 2n`, `0 < n`),
  producing a normalized `1`-based interval `(3n - 2)`-coloring `α` and an equivalence
  `e : Fin n × Bool ≃ W` with `α.incidentColorSet (e (i, b)) = Set.Icc (i + 1) (i + (2n - 1))`,
  `α.minIncidentColor (e (i, b)) = i + 1`, and `α.maxIncidentColor (e (i, b)) = i + (2n - 1)`.
- `SimpleGraph.exists_isNormalizedIntervalEdgeColoring_completeGraph_even`,
  `SimpleGraph.exists_isIntervalEdgeColoring_completeGraph_even`: Petrosyan's theorem with
  duplicate-paired minimum incident colors across `i ∈ Set.Icc 1 n`.
- `SimpleGraph.isIntervalColorable_completeGraph_even`,
  `SimpleGraph.minIntervalColors_completeGraph_even`,
  `SimpleGraph.three_mul_sub_two_le_maxIntervalColors_completeGraph_even`: interval colorability,
  `w(K_{2n}) = 2n - 1`, and `3n - 2 ≤ W(K_{2n})` for even complete graphs.
- `SimpleGraph.exists_isNormalizedIntervalEdgeColoring_completeGraph_fin_two`,
  `SimpleGraph.exists_isNormalizedIntervalEdgeColoring_completeGraph_fin_four`,
  `SimpleGraph.isIntervalColorable_completeGraph_fin_four`,
  `SimpleGraph.minIntervalColors_completeGraph_fin_four`,
  `SimpleGraph.maxIntervalColors_completeGraph_card_four`,
  `SimpleGraph.maxIntervalColors_completeGraph_fin_four`: concrete witnesses on `K₂` and `K₄`.

## References

* Petros A. Petrosyan, Hayk H. Tepanyan, *Interval edge-colorings of composition of graphs*,
  arXiv:1508.00158 (2015) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Canonical round-robin and Petrosyan construction on `Option (ZMod (2 * m + 1))` -/

section CanonicalModel

private def twinToOptionFun (m : ℕ) : Fin (m + 1) × Bool → Option (ZMod (2 * m + 1))
  | (⟨0, _⟩, false) => none
  | (⟨0, _⟩, true) => some 0
  | (⟨r + 1, _⟩, false) => some ((2 * r + 1 : ℕ) : ZMod (2 * m + 1))
  | (⟨r + 1, _⟩, true) => some ((2 * r + 2 : ℕ) : ZMod (2 * m + 1))

private def optionToTwinFun (m : ℕ) : Option (ZMod (2 * m + 1)) → Fin (m + 1) × Bool
  | none => (⟨0, Nat.succ_pos m⟩, false)
  | some x => (⟨(x.val + 1) / 2, by have := x.val_lt; omega⟩, decide (x.val % 2 = 0))

private def petrosyanTwinEquiv (m : ℕ) : Fin (m + 1) × Bool ≃ Option (ZMod (2 * m + 1)) where
  toFun := twinToOptionFun m
  invFun := optionToTwinFun m
  left_inv := by
    rintro ⟨⟨r, hr⟩, b⟩
    rcases r with _ | r <;> cases b
    · rfl
    · simp [twinToOptionFun, optionToTwinFun]
    · have hlt : 2 * r + 1 < 2 * m + 1 := by omega
      have hval : (((2 * r + 1 : ℕ) : ZMod (2 * m + 1))).val = 2 * r + 1 :=
        ZMod.val_natCast_of_lt hlt
      simp only [twinToOptionFun, optionToTwinFun, hval]
      ext <;> simp
      omega
    · have hlt : 2 * r + 2 < 2 * m + 1 := by omega
      have hval : (((2 * r + 2 : ℕ) : ZMod (2 * m + 1))).val = 2 * r + 2 :=
        ZMod.val_natCast_of_lt hlt
      simp only [twinToOptionFun, optionToTwinFun, hval]
      ext <;> simp
      omega
  right_inv := by
    rintro (_ | x)
    · rfl
    · have hxlt : x.val < 2 * m + 1 := x.val_lt
      by_cases hx0 : x.val = 0
      · have hx : x = 0 := (ZMod.val_eq_zero x).mp hx0
        subst hx
        simp only [optionToTwinFun, ZMod.val_zero]
        rfl
      · by_cases heven : x.val % 2 = 0
        · obtain ⟨r, hr⟩ : ∃ r : ℕ, (x.val + 1) / 2 = r + 1 ∧ 2 * r + 2 = x.val :=
            ⟨x.val / 2 - 1, by omega, by omega⟩
          simp only [optionToTwinFun, heven, decide_true]
          have hfin : (⟨(x.val + 1) / 2, by omega⟩ : Fin (m + 1)) = ⟨r + 1, by omega⟩ := by
            ext; exact hr.1
          rw [hfin]
          simp only [twinToOptionFun, hr.2, ZMod.natCast_zmod_val]
        · obtain ⟨r, hr⟩ : ∃ r : ℕ, (x.val + 1) / 2 = r + 1 ∧ 2 * r + 1 = x.val :=
            ⟨(x.val - 1) / 2, by omega, by omega⟩
          simp only [optionToTwinFun, heven, decide_false]
          have hfin : (⟨(x.val + 1) / 2, by omega⟩ : Fin (m + 1)) = ⟨r + 1, by omega⟩ := by
            ext; exact hr.1
          rw [hfin]
          simp only [twinToOptionFun, hr.2, ZMod.natCast_zmod_val]

private def pairIdx (m : ℕ) (v : Option (ZMod (2 * m + 1))) : ℕ :=
  ((petrosyanTwinEquiv m).symm v).1.val

private lemma pairIdx_twin (m : ℕ) (i : Fin (m + 1)) (b : Bool) :
    pairIdx m (petrosyanTwinEquiv m (i, b)) = i.val := by
  simp [pairIdx]

private lemma pairIdx_none (m : ℕ) : pairIdx m none = 0 := rfl

private lemma pairIdx_some (m : ℕ) (x : ZMod (2 * m + 1)) :
    pairIdx m (some x) = (x.val + 1) / 2 := rfl

private lemma pairIdx_le (m : ℕ) (v : Option (ZMod (2 * m + 1))) : pairIdx m v ≤ m :=
  Nat.lt_succ_iff.mp ((petrosyanTwinEquiv m).symm v).1.isLt

private lemma two_mul_half_zmod (m : ℕ) :
    (2 : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1)) = 1 := by
  have hcast :
      (2 : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1)) =
        ((2 * m + 1 + 1 : ℕ) : ZMod (2 * m + 1)) := by
    push_cast
    ring
  rw [hcast, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma eq_of_two_mul_eq (m : ℕ) {a b : ZMod (2 * m + 1)} (h : 2 * a = 2 * b) : a = b := by
  have hinv := two_mul_half_zmod m
  calc
    a = (((m + 1 : ℕ) : ZMod (2 * m + 1)) * 2) * a := by rw [mul_comm _ 2, hinv, one_mul]
    _ = ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (2 * a) := by ring
    _ = ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (2 * b) := by rw [h]
    _ = (((m + 1 : ℕ) : ZMod (2 * m + 1)) * 2) * b := by ring
    _ = b := by rw [mul_comm _ 2, hinv, one_mul]

private def rrIdx (m : ℕ) :
    ∀ u v : Option (ZMod (2 * m + 1)), u ≠ v → ZMod (2 * m + 1)
  | none, none, huv => (huv rfl).elim
  | none, some y, _ => y
  | some x, none, _ => x
  | some x, some y, _ => ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (x + y)

private lemma rrIdx_symm (m : ℕ) {u v : Option (ZMod (2 * m + 1))} (huv : u ≠ v) (hvu : v ≠ u) :
    rrIdx m v u hvu = rrIdx m u v huv := by
  rcases u with _ | x <;> rcases v with _ | y
  · exact (huv rfl).elim
  · rfl
  · rfl
  · simp only [rrIdx, add_comm y x]

private lemma two_mul_rrIdx_some (m : ℕ) {x y : ZMod (2 * m + 1)}
    (h : (some x : Option (ZMod (2 * m + 1))) ≠ some y) :
    2 * rrIdx m (some x) (some y) h = x + y := by
  calc
    2 * rrIdx m (some x) (some y) h =
        (2 * ((m + 1 : ℕ) : ZMod (2 * m + 1))) * (x + y) := by
      dsimp only [rrIdx]
      ring
    _ = 1 * (x + y) := by rw [two_mul_half_zmod]
    _ = x + y := one_mul _

private lemma rrIdx_injective_right (m : ℕ) (u : Option (ZMod (2 * m + 1)))
    {v₁ v₂ : Option (ZMod (2 * m + 1))} (h₁ : u ≠ v₁) (h₂ : u ≠ v₂)
    (heq : rrIdx m u v₁ h₁ = rrIdx m u v₂ h₂) : v₁ = v₂ := by
  rcases u with _ | x
  · rcases v₁ with _ | y₁
    · exact (h₁ rfl).elim
    · rcases v₂ with _ | y₂
      · exact (h₂ rfl).elim
      · exact congrArg some heq
  · rcases v₁ with _ | y₁ <;> rcases v₂ with _ | y₂
    · rfl
    · exfalso
      have h2 := two_mul_rrIdx_some m h₂
      change x = rrIdx m (some x) (some y₂) h₂ at heq
      rw [← heq] at h2
      have hxy : x = y₂ := add_left_cancel (by
        calc
          x + x = 2 * x := by ring
          _ = x + y₂ := h2)
      exact h₂ (congrArg some hxy)
    · exfalso
      have h2 := two_mul_rrIdx_some m h₁
      change rrIdx m (some x) (some y₁) h₁ = x at heq
      rw [heq] at h2
      have hxy : x = y₁ := add_left_cancel (by
        calc
          x + x = 2 * x := by ring
          _ = x + y₁ := h2)
      exact h₁ (congrArg some hxy)
    · have h2₁ := two_mul_rrIdx_some m h₁
      have h2₂ := two_mul_rrIdx_some m h₂
      rw [heq] at h2₁
      exact congrArg some (add_left_cancel (h2₁.symm.trans h2₂))

private lemma rrIdx_surjective_right (m : ℕ) (u : Option (ZMod (2 * m + 1)))
    (k : ZMod (2 * m + 1)) :
    ∃ (v : Option (ZMod (2 * m + 1))) (huv : u ≠ v), rrIdx m u v huv = k := by
  rcases u with _ | x
  · exact ⟨some k, by simp, rfl⟩
  · by_cases hxk : x = k
    · subst hxk
      exact ⟨none, by simp, rfl⟩
    · have hne : (some x : Option (ZMod (2 * m + 1))) ≠ some (2 * k - x) := by
        intro h
        have h' : x = 2 * k - x := Option.some.inj h
        have h2 : 2 * x = 2 * k := by
          calc
            2 * x = x + x := by ring
            _ = (2 * k - x) + x := by congr 1
            _ = 2 * k := sub_add_cancel _ _
        exact hxk (eq_of_two_mul_eq m h2)
      refine ⟨some (2 * k - x), hne, eq_of_two_mul_eq m ?_⟩
      rw [two_mul_rrIdx_some m hne]
      ring

private lemma pairIdx_le_rrIdx_imp (m : ℕ) {u v : Option (ZMod (2 * m + 1))} (huv : u ≠ v)
    (hlt : (rrIdx m u v huv).val < m) (hu : pairIdx m u ≤ (rrIdx m u v huv).val) :
    pairIdx m v ≤ (rrIdx m u v huv).val := by
  rcases u with _ | x <;> rcases v with _ | y
  · exact (huv rfl).elim
  · simp only [rrIdx, pairIdx_some] at hlt ⊢
    omega
  · simp only [pairIdx_none]
    exact Nat.zero_le _
  · set k := rrIdx m (some x) (some y) huv
    simp only [pairIdx_some] at hu ⊢
    have hx : x.val ≤ 2 * k.val := by omega
    let d : ℕ := 2 * k.val - x.val
    have hd_lt : d < 2 * m + 1 := by omega
    have hsum_nat : x.val + d = 2 * k.val := by omega
    have hsum_zmod : (x + (d : ZMod (2 * m + 1))) = 2 * k := by
      have hcast : ((x.val + d : ℕ) : ZMod (2 * m + 1)) = ((2 * k.val : ℕ) : ZMod (2 * m + 1)) :=
        congrArg Nat.cast hsum_nat
      simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hcast
    have hy_eq : y = (d : ZMod (2 * m + 1)) :=
      add_left_cancel ((two_mul_rrIdx_some m huv).symm.trans hsum_zmod.symm)
    have hy_val : y.val = d := by
      rw [hy_eq]
      exact ZMod.val_natCast_of_lt hd_lt
    omega

private lemma pairIdx_le_rrIdx_iff (m : ℕ) {u v : Option (ZMod (2 * m + 1))} (huv : u ≠ v) :
    pairIdx m u ≤ (rrIdx m u v huv).val ↔ pairIdx m v ≤ (rrIdx m u v huv).val := by
  by_cases hlt : (rrIdx m u v huv).val < m
  · refine ⟨pairIdx_le_rrIdx_imp m huv hlt, fun hv ↦ ?_⟩
    have hlt' : (rrIdx m v u huv.symm).val < m := by rwa [rrIdx_symm m huv huv.symm]
    have hv' : pairIdx m v ≤ (rrIdx m v u huv.symm).val := by rwa [rrIdx_symm m huv huv.symm]
    have hu' := pairIdx_le_rrIdx_imp m huv.symm hlt' hv'
    rwa [rrIdx_symm m huv huv.symm] at hu'
  · have hu : pairIdx m u ≤ (rrIdx m u v huv).val := (pairIdx_le m u).trans (Nat.not_lt.mp hlt)
    have hv : pairIdx m v ≤ (rrIdx m u v huv).val := (pairIdx_le m v).trans (Nat.not_lt.mp hlt)
    exact iff_of_true hu hv

/-- Unshifted round-robin edge coloring on `completeGraph (Option (ZMod (2 * m + 1)))` with
palette `Set.Icc 1 (2 * m + 1)`. -/
private def roundRobinLabeling (m : ℕ) :
    (completeGraph (Option (ZMod (2 * m + 1)))).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun u v huv ↦ (rrIdx m u v huv).val + 1) (by
    intro u v huv
    rw [rrIdx_symm m huv huv.symm])

private theorem isNormalizedIntervalEdgeColoring_roundRobinLabeling (m : ℕ) :
    (completeGraph (Option (ZMod (2 * m + 1)))).IsNormalizedIntervalEdgeColoring (2 * m + 1)
      (roundRobinLabeling m) := by
  have hinc : ∀ u : Option (ZMod (2 * m + 1)),
      (roundRobinLabeling m).incidentColorSet u = Set.Ico 1 (1 + (2 * m + 1)) := by
    intro u
    ext c
    simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Ico]
    constructor
    · rintro ⟨v, huv, rfl⟩
      simp only [roundRobinLabeling, EdgeLabeling.get_mk]
      have hlt := (rrIdx m u v huv).val_lt
      omega
    · rintro ⟨hc1, hc2⟩
      obtain ⟨v, huv, hrr⟩ :=
        rrIdx_surjective_right m u ((c - 1 : ℕ) : ZMod (2 * m + 1))
      refine ⟨v, huv, ?_⟩
      simp only [roundRobinLabeling, EdgeLabeling.get_mk, hrr]
      rw [ZMod.val_natCast_of_lt (by omega)]
      omega
  refine ⟨?_, ?_, fun u ↦ ?_⟩
  · rw [isProperEdgeColoring_iff_forall_adj]
    intro u v₁ v₂ h₁ h₂ heq
    change (roundRobinLabeling m).get u v₁ h₁ = (roundRobinLabeling m).get u v₂ h₂ at heq
    simp only [roundRobinLabeling, EdgeLabeling.get_mk] at heq
    exact rrIdx_injective_right m u h₁ h₂ (ZMod.val_injective (2 * m + 1) (by omega))
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with | _ u v =>
      rw [← hinc u]
      exact (roundRobinLabeling m).mem_incidentColorSet_of_adj he
    · rw [← hinc none]
      rintro c ⟨v, huv, rfl⟩
      exact ⟨⟨s(none, v), huv⟩, rfl⟩
  · rw [hinc u]
    exact Set.ordConnected_Ico

private def petrosyanColorFun (m : ℕ) (u v : Option (ZMod (2 * m + 1))) (huv : u ≠ v) : ℕ :=
  let k := (rrIdx m u v huv).val
  if k < pairIdx m u then k + 2 * m + 2 else k + 1

private lemma petrosyanColorFun_symm (m : ℕ) (u v : Option (ZMod (2 * m + 1)))
    (huv : (completeGraph (Option (ZMod (2 * m + 1)))).Adj u v) :
    petrosyanColorFun m v u huv.symm = petrosyanColorFun m u v huv := by
  have hiff : (rrIdx m u v huv).val < pairIdx m v ↔ (rrIdx m u v huv).val < pairIdx m u := by
    rw [← not_le, ← not_le]
    exact not_congr (pairIdx_le_rrIdx_iff m huv).symm
  simp only [petrosyanColorFun, rrIdx_symm m huv huv.symm, hiff]

private def petrosyanLabeling (m : ℕ) :
    (completeGraph (Option (ZMod (2 * m + 1)))).EdgeLabeling ℕ :=
  EdgeLabeling.mk (petrosyanColorFun m) (petrosyanColorFun_symm m)

private lemma incidentColorSet_petrosyanLabeling (m : ℕ) (u : Option (ZMod (2 * m + 1))) :
    (petrosyanLabeling m).incidentColorSet u =
      Set.Icc (pairIdx m u + 1) (pairIdx m u + (2 * m + 1)) := by
  set i := pairIdx m u
  have hi : i ≤ m := pairIdx_le m u
  ext c
  simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
  constructor
  · rintro ⟨v, huv, rfl⟩
    simp only [petrosyanLabeling, EdgeLabeling.get_mk, petrosyanColorFun]
    have hlt := (rrIdx m u v huv).val_lt
    split_ifs with hk <;> omega
  · rintro ⟨hc_lo, hc_hi⟩
    by_cases hc_mid : c ≤ 2 * m + 1
    · let k₀ : ℕ := c - 1
      obtain ⟨v, huv, hrr⟩ := rrIdx_surjective_right m u ((k₀ : ℕ) : ZMod (2 * m + 1))
      have hk₀_val : (((k₀ : ℕ) : ZMod (2 * m + 1))).val = k₀ :=
        ZMod.val_natCast_of_lt (by omega)
      refine ⟨v, huv, ?_⟩
      simp only [petrosyanLabeling, EdgeLabeling.get_mk, petrosyanColorFun, hrr, hk₀_val]
      split_ifs <;> omega
    · let k₀ : ℕ := c - (2 * m + 2)
      obtain ⟨v, huv, hrr⟩ := rrIdx_surjective_right m u ((k₀ : ℕ) : ZMod (2 * m + 1))
      have hk₀_val : (((k₀ : ℕ) : ZMod (2 * m + 1))).val = k₀ :=
        ZMod.val_natCast_of_lt (by omega)
      refine ⟨v, huv, ?_⟩
      simp only [petrosyanLabeling, EdgeLabeling.get_mk, petrosyanColorFun, hrr, hk₀_val]
      split_ifs <;> omega

private theorem isNormalizedIntervalEdgeColoring_petrosyanLabeling (m : ℕ) :
    (completeGraph (Option (ZMod (2 * m + 1)))).IsNormalizedIntervalEdgeColoring
      (3 * (m + 1) - 2) (petrosyanLabeling m) := by
  refine ⟨?_, ?_, fun u ↦ ?_⟩
  · rw [isProperEdgeColoring_iff_forall_adj]
    intro u v₁ v₂ h₁ h₂ heq
    change (petrosyanLabeling m).get u v₁ h₁ = (petrosyanLabeling m).get u v₂ h₂ at heq
    simp only [petrosyanLabeling, EdgeLabeling.get_mk, petrosyanColorFun] at heq
    have hlt₁ := (rrIdx m u v₁ h₁).val_lt
    have hlt₂ := (rrIdx m u v₂ h₂).val_lt
    have hval : (rrIdx m u v₁ h₁).val = (rrIdx m u v₂ h₂).val := by
      split_ifs at heq <;> omega
    exact rrIdx_injective_right m u h₁ h₂ (ZMod.val_injective (2 * m + 1) hval)
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with | _ u v =>
      have hadj : (completeGraph (Option (ZMod (2 * m + 1)))).Adj u v := he
      have hmem : (petrosyanLabeling m).get u v hadj ∈
          Set.Icc (pairIdx m u + 1) (pairIdx m u + (2 * m + 1)) := by
        rw [← incidentColorSet_petrosyanLabeling m u]
        exact (petrosyanLabeling m).mem_incidentColorSet_of_adj hadj
      have hi : pairIdx m u ≤ m := pairIdx_le m u
      rw [Set.mem_Icc, EdgeLabeling.get_eq] at hmem
      rw [Set.mem_Ico]
      omega
    · intro c hc
      rw [Set.mem_Ico] at hc
      by_cases hc_mid : c ≤ 2 * m + 1
      · have hmem : c ∈ (petrosyanLabeling m).incidentColorSet none := by
          rw [incidentColorSet_petrosyanLabeling m none, pairIdx_none, Set.mem_Icc]
          omega
        obtain ⟨v, huv, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hmem
        exact ⟨⟨s(none, v), huv⟩, rfl⟩
      · let u_max := petrosyanTwinEquiv m (⟨m, Nat.lt_succ_self m⟩, false)
        have hmem : c ∈ (petrosyanLabeling m).incidentColorSet u_max := by
          rw [incidentColorSet_petrosyanLabeling m u_max, pairIdx_twin, Set.mem_Icc]
          simp only
          omega
        obtain ⟨v, huv, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hmem
        exact ⟨⟨s(u_max, v), huv⟩, rfl⟩
  · rw [incidentColorSet_petrosyanLabeling m u]
    exact Set.ordConnected_Icc

private lemma minIncidentColor_eq_of_incidentColorSet_eq_Icc {V : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling ℕ} {v : V} {a b : ℕ} (hle : a ≤ b)
    (hinc : C.incidentColorSet v = Set.Icc a b) : C.minIncidentColor v = a := by
  rw [EdgeLabeling.minIncidentColor_def, hinc]
  exact le_antisymm (Nat.sInf_le ⟨le_rfl, hle⟩) (le_csInf ⟨a, le_rfl, hle⟩ fun _ hx ↦ hx.1)

private lemma maxIncidentColor_eq_of_incidentColorSet_eq_Icc {V : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling ℕ} {v : V} {a b : ℕ} (hle : a ≤ b)
    (hinc : C.incidentColorSet v = Set.Icc a b) : C.maxIncidentColor v = b := by
  rw [EdgeLabeling.maxIncidentColor_def, hinc]
  exact le_antisymm (csSup_le ⟨b, hle, le_rfl⟩ fun _ hx ↦ hx.2)
    (le_csSup (Set.finite_Icc a b).bddAbove ⟨hle, le_rfl⟩)

end CanonicalModel

/-! ### Petrosyan's theorem and span invariants on even complete graphs -/

section EvenCompleteGraphs

/-- **Petrosyan's paired-spectrum theorem (twin-equivalence form).** For every `n > 0` and finite
vertex type `W` with `Fintype.card W = 2 * n`, the complete graph `completeGraph W` admits a
normalized `1`-based interval `(3 * n - 2)`-coloring `α` and a twin equivalence
`e : Fin n × Bool ≃ W` such that for each `i : Fin n` and `b : Bool`, the vertex `e (i, b)` has
incident color spectrum `Set.Icc (i + 1) (i + (2 * n - 1))`, minimum incident color `i + 1`, and
maximum incident color `i + (2 * n - 1)`. -/
theorem exists_twinEquiv_isNormalizedIntervalEdgeColoring_completeGraph_even
    {W : Type*} [Fintype W] {n : ℕ} (hn : 0 < n) (hW : Fintype.card W = 2 * n) :
    ∃ (α : (completeGraph W).EdgeLabeling ℕ) (e : Fin n × Bool ≃ W),
      (completeGraph W).IsNormalizedIntervalEdgeColoring (3 * n - 2) α ∧
      ∀ (i : Fin n) (b : Bool),
        α.incidentColorSet (e (i, b)) = Set.Icc (i.val + 1) (i.val + (2 * n - 1)) ∧
        α.minIncidentColor (e (i, b)) = i.val + 1 ∧
        α.maxIncidentColor (e (i, b)) = i.val + (2 * n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hcard : Fintype.card W = Fintype.card (Option (ZMod (2 * m + 1))) := by
    rw [hW, Fintype.card_option, ZMod.card]
    omega
  let φ : W ≃ Option (ZMod (2 * m + 1)) := Fintype.equivOfCardEq hcard
  let iso : completeGraph W ≃g completeGraph (Option (ZMod (2 * m + 1))) := Iso.completeGraph φ
  let α : (completeGraph W).EdgeLabeling ℕ := (petrosyanLabeling m).pullback iso.toHom
  let e : Fin (m + 1) × Bool ≃ W := (petrosyanTwinEquiv m).trans φ.symm
  refine ⟨α, e, (isNormalizedIntervalEdgeColoring_petrosyanLabeling m).pullback_iso iso,
    fun i b ↦ ?_⟩
  have hφe : iso (e (i, b)) = petrosyanTwinEquiv m (i, b) := by
    change φ (φ.symm (petrosyanTwinEquiv m (i, b))) = petrosyanTwinEquiv m (i, b)
    exact φ.apply_symm_apply _
  have hinc : α.incidentColorSet (e (i, b)) =
      Set.Icc (i.val + 1) (i.val + (2 * (m + 1) - 1)) := by
    rw [(petrosyanLabeling m).incidentColorSet_pullback_iso iso (e (i, b)), hφe,
      incidentColorSet_petrosyanLabeling, pairIdx_twin]
    rfl
  have hle : i.val + 1 ≤ i.val + (2 * (m + 1) - 1) := by omega
  exact ⟨hinc, minIncidentColor_eq_of_incidentColorSet_eq_Icc hle hinc,
    maxIncidentColor_eq_of_incidentColorSet_eq_Icc hle hinc⟩

/-- **Petrosyan's theorem on even complete graphs (normalized form).** For every `n > 0` and finite
vertex type `W` of cardinality `2 * n`, `completeGraph W` admits a normalized `1`-based interval
`(3 * n - 2)`-coloring `α` such that every value `i ∈ Set.Icc 1 n` is achieved as
`α.minIncidentColor` at two distinct vertices of `W`. -/
theorem exists_isNormalizedIntervalEdgeColoring_completeGraph_even
    {W : Type*} [Fintype W] {n : ℕ} (hn : 0 < n) (hW : Fintype.card W = 2 * n) :
    ∃ α : (completeGraph W).EdgeLabeling ℕ,
      (completeGraph W).IsNormalizedIntervalEdgeColoring (3 * n - 2) α ∧
      ∀ i ∈ Set.Icc 1 n, ∃ v₁ v₂ : W, v₁ ≠ v₂ ∧
        α.minIncidentColor v₁ = i ∧ α.minIncidentColor v₂ = i := by
  obtain ⟨α, e, hα, hspec⟩ :=
    exists_twinEquiv_isNormalizedIntervalEdgeColoring_completeGraph_even hn hW
  refine ⟨α, hα, fun i hi ↦ ?_⟩
  rw [Set.mem_Icc] at hi
  let idx : Fin n := ⟨i - 1, by omega⟩
  have hidx : idx.val + 1 = i := by
    dsimp only [idx]
    omega
  refine ⟨e (idx, false), e (idx, true), ?_, ?_, ?_⟩
  · intro heq
    have hpair := e.injective heq
    exact Bool.false_ne_true (congrArg Prod.snd hpair)
  · rw [(hspec idx false).2.1, hidx]
  · rw [(hspec idx true).2.1, hidx]

/-- **Petrosyan's theorem on even complete graphs.** For every `n > 0` and finite vertex type `W`
of cardinality `2 * n`, `completeGraph W` admits an interval `(3 * n - 2)`-coloring `α` such that
every value `i ∈ Set.Icc 1 n` appears as `α.minIncidentColor` at two distinct vertices of `W`. -/
theorem exists_isIntervalEdgeColoring_completeGraph_even
    {W : Type*} [Fintype W] {n : ℕ} (hn : 0 < n) (hW : Fintype.card W = 2 * n) :
    ∃ α : (completeGraph W).EdgeLabeling ℕ,
      (completeGraph W).IsIntervalEdgeColoring (3 * n - 2) α ∧
      ∀ i ∈ Set.Icc 1 n, ∃ v₁ v₂ : W, v₁ ≠ v₂ ∧
        α.minIncidentColor v₁ = i ∧ α.minIncidentColor v₂ = i := by
  obtain ⟨α, hα, hpair⟩ := exists_isNormalizedIntervalEdgeColoring_completeGraph_even hn hW
  exact ⟨α, hα.isIntervalEdgeColoring, hpair⟩

/-- Every nonempty complete graph of even order `2 * n` (`0 < n`) is interval colorable. -/
theorem isIntervalColorable_completeGraph_even
    {W : Type*} [Fintype W] {n : ℕ} (hn : 0 < n) (hW : Fintype.card W = 2 * n) :
    (completeGraph W).IsIntervalColorable := by
  obtain ⟨α, hα, _⟩ := exists_isIntervalEdgeColoring_completeGraph_even hn hW
  exact ⟨3 * n - 2, by omega, α, hα⟩

/-- The minimum interval-coloring span `w(K_{2n})` of a complete graph on `2 * n` vertices (`0 < n`)
equals `2 * n - 1`. -/
theorem minIntervalColors_completeGraph_even
    {W : Type*} [Fintype W] {n : ℕ} (hn : 0 < n) (hW : Fintype.card W = 2 * n) :
    (completeGraph W).minIntervalColors = 2 * n - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hcard : Fintype.card W = Fintype.card (Option (ZMod (2 * m + 1))) := by
    rw [hW, Fintype.card_option, ZMod.card]
    omega
  let iso : completeGraph W ≃g completeGraph (Option (ZMod (2 * m + 1))) :=
    Iso.completeGraph (Fintype.equivOfCardEq hcard)
  rw [iso.minIntervalColors_eq]
  have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [hsub]
  refine le_antisymm ?_ ?_
  · exact IsIntervalColorable.minIntervalColors_le (by omega)
      (isNormalizedIntervalEdgeColoring_roundRobinLabeling m).isIntervalEdgeColoring
  · have hcol : (completeGraph (Option (ZMod (2 * m + 1)))).IsIntervalColorable :=
      ⟨2 * m + 1, by omega, roundRobinLabeling m,
        (isNormalizedIntervalEdgeColoring_roundRobinLabeling m).isIntervalEdgeColoring⟩
    obtain ⟨ht, C, hC⟩ := hcol.minIntervalColors_mem
    obtain ⟨c₁, hc₁⟩ := hC.exists_range_eq_Ico
    have hsub_inc : C.incidentColorSet none ⊆ Set.Ico c₁ (c₁ +
        (completeGraph (Option (ZMod (2 * m + 1)))).minIntervalColors) := by
      rw [← hc₁]
      rintro c ⟨v, huv, rfl⟩
      exact ⟨⟨s(none, v), huv⟩, rfl⟩
    have hle := Set.ncard_le_ncard hsub_inc (Set.finite_Ico _ _)
    have hreg : (completeGraph (Option (ZMod (2 * m + 1)))).IsRegularOfDegree (2 * m + 1) := by
      have hcard_opt : Fintype.card (Option (ZMod (2 * m + 1))) - 1 = 2 * m + 1 := by
        rw [Fintype.card_option, ZMod.card]
        omega
      simpa [hcard_opt] using
        (IsRegularOfDegree.top : (⊤ : SimpleGraph (Option (ZMod (2 * m + 1)))).IsRegularOfDegree _)
    rw [hC.ncard_incidentColorSet_eq_degree none, hreg none, ← Finset.coe_Ico,
      Set.ncard_coe_finset, Nat.card_Ico] at hle
    omega

/-- Petrosyan's lower bound `3 * n - 2 ≤ W(K_{2n})` on the maximum interval-coloring span of a
complete graph on `2 * n` vertices (`0 < n`). -/
theorem three_mul_sub_two_le_maxIntervalColors_completeGraph_even
    {W : Type*} [Fintype W] {n : ℕ} (hn : 0 < n) (hW : Fintype.card W = 2 * n) :
    3 * n - 2 ≤ (completeGraph W).maxIntervalColors := by
  obtain ⟨α, hα, _⟩ := exists_isIntervalEdgeColoring_completeGraph_even hn hW
  exact IsIntervalColorable.le_maxIntervalColors (by omega) hα

end EvenCompleteGraphs

/-! ### Concrete witnesses on `Fin 2` (`K₂`) and `Fin 4` (`K₄`) -/

section ConcreteWitnesses

/-- Concrete witness on `K₂` (`completeGraph (Fin 2)`): normalized `1`-based interval `1`-coloring
whose two vertices both have minimum incident color `1`. -/
theorem exists_isNormalizedIntervalEdgeColoring_completeGraph_fin_two :
    ∃ α : (completeGraph (Fin 2)).EdgeLabeling ℕ,
      (completeGraph (Fin 2)).IsNormalizedIntervalEdgeColoring 1 α ∧
      α.minIncidentColor 0 = 1 ∧ α.minIncidentColor 1 = 1 := by
  obtain ⟨α, hα, hpair⟩ :=
    exists_isNormalizedIntervalEdgeColoring_completeGraph_even (W := Fin 2) (n := 1)
      Nat.one_pos (by simp)
  obtain ⟨v₁, v₂, hne, hv₁, hv₂⟩ := hpair 1 ⟨le_rfl, le_rfl⟩
  refine ⟨α, hα, ?_⟩
  fin_cases v₁ <;> fin_cases v₂
  · exact (hne rfl).elim
  · exact ⟨hv₁, hv₂⟩
  · exact ⟨hv₂, hv₁⟩
  · exact (hne rfl).elim

/-- Concrete witness on `K₄` (`completeGraph (Fin 4)`): normalized `1`-based interval `4`-coloring
pairing `Fin 4` into two twin pairs of minimum incident colors `1` and `2`. -/
theorem exists_isNormalizedIntervalEdgeColoring_completeGraph_fin_four :
    ∃ α : (completeGraph (Fin 4)).EdgeLabeling ℕ,
      (completeGraph (Fin 4)).IsNormalizedIntervalEdgeColoring 4 α ∧
      ∀ i ∈ Set.Icc 1 2, ∃ v₁ v₂ : Fin 4, v₁ ≠ v₂ ∧
        α.minIncidentColor v₁ = i ∧ α.minIncidentColor v₂ = i :=
  exists_isNormalizedIntervalEdgeColoring_completeGraph_even (W := Fin 4) (n := 2)
    Nat.two_pos (by simp)

/-- The complete graph `K₄` (`completeGraph (Fin 4)`) is interval colorable. -/
theorem isIntervalColorable_completeGraph_fin_four :
    (completeGraph (Fin 4)).IsIntervalColorable :=
  isIntervalColorable_completeGraph_even (n := 2) Nat.two_pos (by simp)

/-- The minimum interval-coloring span `w(K₄)` of `completeGraph (Fin 4)` equals `3`. -/
theorem minIntervalColors_completeGraph_fin_four :
    (completeGraph (Fin 4)).minIntervalColors = 3 :=
  minIntervalColors_completeGraph_even (n := 2) Nat.two_pos (by simp)

private lemma le_four_of_isNormalizedIntervalEdgeColoring_completeGraph_card_four
    {W : Type*} [Fintype W] (hW : Fintype.card W = 4) {t : ℕ} (ht : 0 < t)
    {C : (completeGraph W).EdgeLabeling ℕ}
    (hC : (completeGraph W).IsNormalizedIntervalEdgeColoring t C) : t ≤ 4 := by
  classical
  have hreg : (completeGraph W).IsRegularOfDegree 3 := by
    have hcard : Fintype.card W - 1 = 3 := by omega
    simpa [hcard] using (IsRegularOfDegree.top : (⊤ : SimpleGraph W).IsRegularOfDegree _)
  have hnot_iso : ∀ v : W, ¬ (completeGraph W).IsIsolated v := by
    intro v hv
    have hdeg : (completeGraph W).degree v = 0 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hv u ((mem_neighborFinset _ v u).mp hu)
    have := hreg v
    omega
  have hrange := hC.range_eq_Icc
  have h1_mem : 1 ∈ Set.range C := hrange ▸ ⟨le_rfl, ht⟩
  have ht_mem : t ∈ Set.range C := hrange ▸ ⟨ht, le_rfl⟩
  obtain ⟨⟨e₁, he₁⟩, hC₁⟩ := h1_mem
  obtain ⟨⟨e₂, he₂⟩, hCt⟩ := ht_mem
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  have hmin_u₁ : C.minIncidentColor u₁ = 1 :=
    le_antisymm (hC₁ ▸ C.minIncidentColor_le_of_adj he₁)
      (hC.one_le_minIncidentColor (hnot_iso u₁))
  have hmin_v₁ : C.minIncidentColor v₁ = 1 := by
    have hget : C.get v₁ u₁ he₁.symm = 1 := by
      rw [EdgeLabeling.get_comm]
      exact hC₁
    exact le_antisymm (hget ▸ C.minIncidentColor_le_of_adj he₁.symm)
      (hC.one_le_minIncidentColor (hnot_iso v₁))
  have hmax_u₁ : C.maxIncidentColor u₁ = 3 := by
    have h := hC.isIntervalEdgeColoring.maxIncidentColor_add_one_eq (hnot_iso u₁)
    rw [hmin_u₁, hreg u₁] at h
    omega
  have hmax_v₁ : C.maxIncidentColor v₁ = 3 := by
    have h := hC.isIntervalEdgeColoring.maxIncidentColor_add_one_eq (hnot_iso v₁)
    rw [hmin_v₁, hreg v₁] at h
    omega
  have hmax_u₂ : C.maxIncidentColor u₂ = t :=
    le_antisymm (hC.maxIncidentColor_le u₂)
      (hCt ▸ C.le_maxIncidentColor_of_adj he₂
        (hC.isIntervalEdgeColoring.finite_incidentColorSet u₂))
  have hspan_u₂ : t + 1 = C.minIncidentColor u₂ + 3 := by
    have h := hC.isIntervalEdgeColoring.maxIncidentColor_add_one_eq (hnot_iso u₂)
    rwa [hmax_u₂, hreg u₂] at h
  by_cases hu₂₁ : u₂ = u₁
  · subst hu₂₁; omega
  · by_cases hv₂₁ : u₂ = v₁
    · subst hv₂₁; omega
    · have hadj₁ : (completeGraph W).Adj u₂ u₁ := hu₂₁
      have hadj₂ : (completeGraph W).Adj u₂ v₁ := hv₂₁
      let c₁ := C.get u₂ u₁ hadj₁
      let c₂ := C.get u₂ v₁ hadj₂
      have hc₁_le : c₁ ≤ 3 := by
        have h : C.get u₁ u₂ hadj₁.symm ≤ C.maxIncidentColor u₁ :=
          C.le_maxIncidentColor_of_adj hadj₁.symm
            (hC.isIntervalEdgeColoring.finite_incidentColorSet u₁)
        rw [EdgeLabeling.get_comm, hmax_u₁] at h
        exact h
      have hc₂_le : c₂ ≤ 3 := by
        have h : C.get v₁ u₂ hadj₂.symm ≤ C.maxIncidentColor v₁ :=
          C.le_maxIncidentColor_of_adj hadj₂.symm
            (hC.isIntervalEdgeColoring.finite_incidentColorSet v₁)
        rw [EdgeLabeling.get_comm, hmax_v₁] at h
        exact h
      have hc_ne : c₁ ≠ c₂ := fun heq ↦
        he₁ (isProperEdgeColoring_iff_forall_adj.mp hC.1 u₂ u₁ v₁ hadj₁ hadj₂ heq)
      have hmin_le₁ : C.minIncidentColor u₂ ≤ c₁ := C.minIncidentColor_le_of_adj hadj₁
      have hmin_le₂ : C.minIncidentColor u₂ ≤ c₂ := C.minIncidentColor_le_of_adj hadj₂
      omega

/-- On any `4`-vertex complete graph (`Fintype.card W = 4`), the maximum interval-coloring span
`W(K₄)` equals `4`, matching Petrosyan's `(3 * 2 - 2)`-coloring. -/
theorem maxIntervalColors_completeGraph_card_four {W : Type*} [Fintype W]
    (hW : Fintype.card W = 4) : (completeGraph W).maxIntervalColors = 4 := by
  refine le_antisymm ?_ ?_
  · have hcol : (completeGraph W).IsIntervalColorable :=
      isIntervalColorable_completeGraph_even (n := 2) Nat.two_pos hW
    obtain ⟨ht, C₀, hC₀⟩ := hcol.maxIntervalColors_mem
    obtain ⟨C, hC⟩ := hC₀.exists_isNormalizedIntervalEdgeColoring ht
    exact le_four_of_isNormalizedIntervalEdgeColoring_completeGraph_card_four hW ht hC
  · simpa using three_mul_sub_two_le_maxIntervalColors_completeGraph_even (n := 2) Nat.two_pos hW

/-- The maximum interval-coloring span `W(K₄)` of `completeGraph (Fin 4)` equals `4`. -/
theorem maxIntervalColors_completeGraph_fin_four :
    (completeGraph (Fin 4)).maxIntervalColors = 4 :=
  maxIntervalColors_completeGraph_card_four (by simp)

end ConcreteWitnesses

end SimpleGraph
