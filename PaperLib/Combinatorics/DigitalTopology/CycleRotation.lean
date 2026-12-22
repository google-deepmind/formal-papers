module

public import PaperLib.Combinatorics.DigitalTopology.Homotopy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle Rotations, Homotopy Rigidity, and $\Psi$-Isolation

Reusable digital topology theory for rotations on cycle graphs `SimpleGraph.cycleGraph n`:
1. Bundled digital cycle rotations `SimpleGraph.cycleRotate n j` (`i ↦ i + j`), composition and
   identity laws (`cycleRotate_zero`, `cycleRotate_add`), injectivity (`cycleRotate_inj`), and
   pairwise digital homotopy (`cycleRotate_digitalHomotopic`).
2. Cycle Rotation Rigidity (`4 < n`): every digital self-map pointwise `AdjOrEq` to a rotation is
   itself a rotation (`SimpleGraph.DigitalMap.exists_rotate_of_adjOrEq_rotate`), and every digital
   self-map digitally homotopic to the identity is a rotation
   (`SimpleGraph.DigitalMap.exists_rotate_of_digitalHomotopic_id`).
3. $\Psi$-isolation of distinct rotations (`4 < n`): distinct rotations fail the Lupton–Oprea–
   Scoville $\Psi$-adjacency condition (`SimpleGraph.not_psiAdj_cycleRotate_of_ne`), and any finite
   $\Psi$-chain starting at `cycleRotate n j` is constant
   (`SimpleGraph.eq_of_psiChain_cycleRotate`).
4. Sharpness witness at `n = 4`
   (`SimpleGraph.not_exists_rotate_of_digitalHomotopic_id_four_witness`): on `cycleGraph 4`,
   `![1, 1, 2, 2]` is `1`-step digitally homotopic to `id` yet is not a rotation.

## Main declarations

- `SimpleGraph.cycleRotate`, `SimpleGraph.cycleRotate_def`, `SimpleGraph.cycleRotate_apply`,
  `SimpleGraph.cycleRotate_zero`, `SimpleGraph.cycleRotate_add`, `SimpleGraph.cycleRotate_inj`,
  `SimpleGraph.cycleRotate_digitalHomotopic`.
- `SimpleGraph.DigitalMap.exists_rotate_of_adjOrEq_rotate`,
  `SimpleGraph.DigitalMap.exists_rotate_of_digitalHomotopic_id`.
- `SimpleGraph.not_psiAdj_cycleRotate_of_ne`, `SimpleGraph.DigitalMap.eq_cycleRotate_of_psiAdj`,
  `SimpleGraph.eq_of_psiChain_cycleRotate`.
- `SimpleGraph.not_exists_rotate_of_digitalHomotopic_id_four_witness`.

## References

* Laurence Boxer, *Hyperspaces and Function Graphs in Digital Topology*, arXiv:2108.13310 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Cycle Rotations and Homotopy -/

section CycleRotations

/-- Rotation of `SimpleGraph.cycleGraph n` by `j : Fin n`, sending each vertex `i` to `i + j`. -/
def cycleRotate (n : ℕ) (j : Fin n) : DigitalMap (cycleGraph n) (cycleGraph n) where
  toFun i := i + j
  map_adjOrEq' {a b} hab := by
    have hne : NeZero n := ⟨j.pos.ne'⟩
    exact adjOrEq_iff.mpr (Or.inl (cycleGraph_adj'.mpr
      (by simpa only [add_sub_add_right_eq_sub] using cycleGraph_adj'.mp hab)))

/-- Definitional unfolding of `SimpleGraph.cycleRotate` on vertices. -/
theorem cycleRotate_def (n : ℕ) (j : Fin n) :
    (cycleRotate n j : Fin n → Fin n) = fun i ↦ i + j := rfl

/-- Evaluation of `SimpleGraph.cycleRotate` at vertex `i : Fin n`. -/
@[simp, grind =] theorem cycleRotate_apply (n : ℕ) (j i : Fin n) :
    cycleRotate n j i = i + j := rfl

/-- Rotating `SimpleGraph.cycleGraph n` by `0` is the identity digital map. -/
@[simp, grind =] theorem cycleRotate_zero (n : ℕ) [NeZero n] :
    cycleRotate n 0 = DigitalMap.id (cycleGraph n) :=
  DigitalMap.ext fun i ↦ add_zero i

/-- Composing two rotations of `SimpleGraph.cycleGraph n` adds their shift parameters. -/
@[simp, grind =] theorem cycleRotate_add (n : ℕ) (j k : Fin n) :
    (cycleRotate n j).comp (cycleRotate n k) = cycleRotate n (j + k) := by
  have hne : NeZero n := ⟨j.pos.ne'⟩
  exact DigitalMap.ext fun i ↦ (add_assoc i k j).trans (congrArg (i + ·) (add_comm k j))

/-- Distinct shift parameters yield distinct digital maps `SimpleGraph.cycleRotate n` when
`0 < n`. -/
theorem cycleRotate_inj {n : ℕ} (hn : 0 < n) : Function.Injective (cycleRotate n) := by
  have hne : NeZero n := ⟨hn.ne'⟩
  intro j k hjk
  simpa only [cycleRotate_apply, zero_add] using DFunLike.congr_fun hjk 0

private lemma val_nsmul_one_eq_mod {n : ℕ} [NeZero n] :
    ∀ d : ℕ, (d • (1 : Fin n)).val = d % n
  | 0 => by rw [zero_nsmul, Fin.val_zero, Nat.zero_mod]
  | d + 1 => by
      rw [add_nsmul, one_nsmul, Fin.val_add, val_nsmul_one_eq_mod d, Fin.val_one', ← Nat.add_mod]

private lemma val_nsmul_one {n : ℕ} [NeZero n] (x : Fin n) : x.val • (1 : Fin n) = x :=
  Fin.ext ((val_nsmul_one_eq_mod x.val).trans (Nat.mod_eq_of_lt x.isLt))

private lemma cycleGraph_adjOrEq_add_one :
    ∀ {n : ℕ} [NeZero n] (x : Fin n), (cycleGraph n).AdjOrEq x (x + 1)
  | 0, _, x => x.elim0
  | 1, _, _ => adjOrEq_iff.mpr (Or.inr (Subsingleton.elim _ _))
  | _ + 2, _, x =>
      adjOrEq_iff.mpr (Or.inl (cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left x 1))))

private lemma cycleRotate_digitalHomotopic_nsmul {n : ℕ} [NeZero n] (j : Fin n) :
    ∀ d : ℕ, DigitalHomotopic (cycleRotate n j) (cycleRotate n (j + d • 1))
  | 0 => by simpa only [zero_nsmul, add_zero] using DigitalHomotopic.refl (cycleRotate n j)
  | d + 1 =>
      (cycleRotate_digitalHomotopic_nsmul j d).trans <|
        DigitalHomotopic.of_adjOrEq fun x ↦ by
          simpa only [cycleRotate_apply, add_nsmul, one_nsmul, ← add_assoc] using
            cycleGraph_adjOrEq_add_one (x + j + d • 1)

/-- Every pair of rotations on `SimpleGraph.cycleGraph n` (`0 < n`) is digitally homotopic. -/
theorem cycleRotate_digitalHomotopic {n : ℕ} {j k : Fin n} (hn : 0 < n) :
    DigitalHomotopic (cycleRotate n j) (cycleRotate n k) := by
  have hne : NeZero n := ⟨hn.ne'⟩
  have hstep := cycleRotate_digitalHomotopic_nsmul j (k - j).val
  rwa [val_nsmul_one, add_sub_cancel] at hstep

end CycleRotations

/-! ### 2. Cycle Rotation Rigidity Theorem -/

section CycleRotationRigidity

private lemma val_one_add_one {n : ℕ} [NeZero n] (hn : 2 < n) : (1 + 1 : Fin n).val = 2 := by
  simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt (by omega : 2 < n)]

private lemma cycleGraph_adjOrEq_iff_val_le_two {n : ℕ} (hn : 2 < n) [NeZero n] {u v : Fin n} :
    (cycleGraph n).AdjOrEq u v ↔ (v - u + 1).val ≤ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [adjOrEq_iff, cycleGraph_adj]
  have h0 : (0 : Fin (m + 3)).val = 0 := rfl
  have h1 : (1 : Fin (m + 3)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have h2 : (1 + 1 : Fin (m + 3)).val = 2 := val_one_add_one (by omega)
  constructor
  · rintro ((huv | hvu) | rfl)
    · have hw : v - u + 1 = 0 := by
        calc
          v - u + 1 = v - u + (u - v) := by rw [huv]
          _ = 0 := by abel
      rw [hw, h0]; omega
    · rw [hvu, h2]
    · rw [sub_self, zero_add, h1]; omega
  · intro hle
    generalize hk : (v - u + 1).val = k at hle
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · left; left
      have hz : v - u + 1 = 0 := Fin.ext (hk.trans h0.symm)
      calc
        u - v = 1 - (v - u + 1) := by abel
        _ = 1 := by rw [hz, sub_zero]
    · right
      have hz : v - u + 1 = 1 := Fin.ext (hk.trans h1.symm)
      have hvu : v - u = 0 := add_right_cancel (hz.trans (zero_add 1).symm)
      exact (sub_eq_zero.mp hvu).symm
    · left; right
      have hz : v - u + 1 = 1 + 1 := Fin.ext (hk.trans h2.symm)
      exact add_right_cancel hz

private lemma val_sub_add_two_of_le_two {n : ℕ} (hn : 4 < n) [NeZero n] {a b : Fin n}
    (ha : a.val ≤ 2) (hb : b.val ≤ 2) :
    (a - b + (1 + 1)).val = a.val + 2 - b.val := by
  let c : Fin n := ⟨a.val + 2 - b.val, by omega⟩
  suffices hEq : a - b + (1 + 1) = c from congrArg Fin.val hEq
  have hcb : c + b = a + (1 + 1) := by
    apply Fin.ext
    have h2 : (1 + 1 : Fin n).val = 2 := val_one_add_one (by omega)
    rw [Fin.val_add, Fin.val_add, h2]
    dsimp only [c]
    rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
  calc
    a - b + (1 + 1) = a + (1 + 1) - b := by abel
    _ = c + b - b := by rw [hcb]
    _ = c := add_sub_cancel_right c b

private lemma exists_rotate_of_adjOrEq_id {n : ℕ} (hn : 4 < n)
    (g : DigitalMap (cycleGraph n) (cycleGraph n))
    (hg : ∀ i : Fin n, (cycleGraph n).AdjOrEq i (g i)) :
    ∃ d : Fin n, g = cycleRotate n d := by
  have hne : NeZero n := ⟨by omega⟩
  let s : Fin n → ℕ := fun i ↦ (g i - i + 1).val
  have hs_le : ∀ i : Fin n, s i ≤ 2 := fun i ↦
    (cycleGraph_adjOrEq_iff_val_le_two (by omega)).mp (hg i)
  have hs_step : ∀ i : Fin n, s (i + 1) ≤ s i := by
    intro i
    have hadj : (cycleGraph n).Adj i (i + 1) := by
      refine cycleGraph_adj'.mpr (Or.inr ?_)
      rw [add_sub_cancel_left, Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    have hgi : (g (i + 1) - g i + 1).val ≤ 2 :=
      (cycleGraph_adjOrEq_iff_val_le_two (by omega)).mp (g.map_adjOrEq hadj)
    have hdecomp :
        g (i + 1) - g i + 1 = (g (i + 1) - (i + 1) + 1) - (g i - i + 1) + (1 + 1) := by
      abel
    rw [hdecomp, val_sub_add_two_of_le_two hn (hs_le (i + 1)) (hs_le i)] at hgi
    change (g (i + 1) - (i + 1) + 1).val ≤ (g i - i + 1).val
    generalize (g (i + 1) - (i + 1) + 1).val = u, (g i - i + 1).val = v at hgi ⊢
    omega
  have hs_shift : ∀ (m : ℕ) (x : Fin n), s (x + m • 1) ≤ s x := by
    intro m
    induction m with
    | zero => intro x; rw [zero_nsmul, add_zero]
    | succ m ih =>
        intro x
        rw [add_nsmul, one_nsmul, ← add_assoc]
        exact (hs_step (x + m • 1)).trans (ih x)
  refine ⟨g 0, DigitalMap.ext fun i ↦ ?_⟩
  have hle₁ : s i ≤ s 0 := by
    simpa only [zero_add, val_nsmul_one] using hs_shift i.val 0
  have hn_nsmul : n • (1 : Fin n) = 0 :=
    Fin.ext ((val_nsmul_one_eq_mod n).trans (Nat.mod_self n))
  have hi_add : i + (n - i.val) • (1 : Fin n) = 0 := by
    calc
      i + (n - i.val) • (1 : Fin n) = i.val • (1 : Fin n) + (n - i.val) • (1 : Fin n) := by
        rw [val_nsmul_one]
      _ = (i.val + (n - i.val)) • (1 : Fin n) := (add_nsmul 1 i.val (n - i.val)).symm
      _ = n • (1 : Fin n) := by rw [Nat.add_sub_of_le i.isLt.le]
      _ = 0 := hn_nsmul
  have hle₂ : s 0 ≤ s i := by
    simpa only [hi_add] using hs_shift (n - i.val) i
  have hfeq : g i - i + 1 = g 0 - 0 + 1 := Fin.ext (le_antisymm hle₁ hle₂)
  have hsub : g i - i = g 0 := by
    simpa only [sub_zero] using add_right_cancel hfeq
  calc
    g i = i + (g i - i) := by abel
    _ = i + g 0 := by rw [hsub]

/-- **One-Step Cycle Rotation Rigidity**: for `4 < n`, any digital self-map `f` on `cycleGraph n`
satisfying `(cycleGraph n).AdjOrEq (i + j) (f i)` for every `i : Fin n` is a rotation
`cycleRotate n k`. -/
theorem DigitalMap.exists_rotate_of_adjOrEq_rotate {n : ℕ}
    (f : DigitalMap (cycleGraph n) (cycleGraph n)) (hn : 4 < n) {j : Fin n}
    (hf : ∀ i : Fin n, (cycleGraph n).AdjOrEq (i + j) (f i)) :
    ∃ k : Fin n, f = cycleRotate n k := by
  have hne : NeZero n := ⟨by omega⟩
  let g : DigitalMap (cycleGraph n) (cycleGraph n) := (cycleRotate n (-j)).comp f
  have hg : ∀ i : Fin n, (cycleGraph n).AdjOrEq i (g i) := by
    intro i
    simpa only [g, DigitalMap.comp_apply, cycleRotate_apply, add_neg_cancel_right] using
      (cycleRotate n (-j)).map_adjOrEq_of_adjOrEq (hf i)
  obtain ⟨d, hd⟩ := exists_rotate_of_adjOrEq_id hn g hg
  refine ⟨d + j, DigitalMap.ext fun i ↦ ?_⟩
  have hdi : f i + -j = i + d := DFunLike.congr_fun hd i
  calc
    f i = f i + -j + j := by abel
    _ = i + d + j := by rw [hdi]
    _ = cycleRotate n (d + j) i := by rw [cycleRotate_apply, add_assoc]

/-- **Cycle Rotation Rigidity Theorem** (Boxer–Staecker): for `4 < n`, every digital self-map `f`
on `cycleGraph n` that is digitally homotopic to `DigitalMap.id (cycleGraph n)` equals
`cycleRotate n j` for some `j : Fin n`. -/
theorem DigitalMap.exists_rotate_of_digitalHomotopic_id {n : ℕ}
    (f : DigitalMap (cycleGraph n) (cycleGraph n)) (hn : 4 < n)
    (hf : DigitalHomotopic f (DigitalMap.id (cycleGraph n))) :
    ∃ j : Fin n, f = cycleRotate n j := by
  have hne : NeZero n := ⟨by omega⟩
  obtain ⟨m, ⟨F⟩⟩ := hf.symm
  have hslice : ∀ r : ℕ, (hr : r ≤ m) →
      ∃ j : Fin n, F.atTime ⟨r, Nat.lt_succ_of_le hr⟩ = cycleRotate n j := by
    intro r
    induction r with
    | zero =>
        intro _
        exact ⟨0, F.atTime_zero.trans (cycleRotate_zero n).symm⟩
    | succ r ih =>
        intro hr1
        obtain ⟨j, hj⟩ := ih (by omega)
        have hstep : ∀ i : Fin n,
            (cycleGraph n).AdjOrEq (i + j) (F.atTime ⟨r + 1, Nat.lt_succ_of_le hr1⟩ i) := by
          intro i
          have hpath : (pathGraph (m + 1)).Adj ⟨r, by omega⟩ ⟨r + 1, Nat.lt_succ_of_le hr1⟩ :=
            pathGraph_adj.mpr (Or.inl rfl)
          have hadj := F.adj_time i hpath
          rwa [← F.atTime_apply, hj, cycleRotate_apply] at hadj
        exact (F.atTime ⟨r + 1, Nat.lt_succ_of_le hr1⟩).exists_rotate_of_adjOrEq_rotate hn hstep
  obtain ⟨j, hj⟩ := hslice m le_rfl
  exact ⟨j, F.atTime_last.symm.trans hj⟩

end CycleRotationRigidity

/-! ### 3. $\Psi$-Isolation of Distinct Rotations -/

section PsiIsolation

/-- For `4 < n`, distinct rotations `cycleRotate n j` and `cycleRotate n k` (`j ≠ k`) do not
satisfy the $\Psi$-adjacency condition on `cycleGraph n`. -/
theorem not_psiAdj_cycleRotate_of_ne {n : ℕ} (hn : 4 < n) {j k : Fin n} (hjk : j ≠ k) :
    ¬ ∀ x₀ x₁ : Fin n, (cycleGraph n).AdjOrEq x₀ x₁ →
      (cycleGraph n).AdjOrEq (cycleRotate n j x₀) (cycleRotate n k x₁) := by
  have hne : NeZero n := ⟨by omega⟩
  intro hpsi
  have hadj_neg : (cycleGraph n).AdjOrEq (0 : Fin n) (-1) := by
    rw [cycleGraph_adjOrEq_iff_val_le_two (by omega), sub_zero, neg_add_cancel]
    exact Nat.zero_le 2
  have hadj_pos : (cycleGraph n).AdjOrEq (0 : Fin n) 1 := by
    rw [cycleGraph_adjOrEq_iff_val_le_two (by omega), sub_zero, val_one_add_one (by omega)]
  have hle₀ : (k - j).val ≤ 2 := by
    have h₁ := (cycleGraph_adjOrEq_iff_val_le_two (by omega)).mp (hpsi 0 (-1) hadj_neg)
    rw [cycleRotate_apply, cycleRotate_apply, zero_add,
      show -1 + k - j + 1 = k - j from by abel] at h₁
    exact h₁
  have hle₂ : (k - j + (1 + 1)).val ≤ 2 := by
    have h₂ := (cycleGraph_adjOrEq_iff_val_le_two (by omega)).mp (hpsi 0 1 hadj_pos)
    rw [cycleRotate_apply, cycleRotate_apply, zero_add,
      show 1 + k - j + 1 = k - j + (1 + 1) from by abel] at h₂
    exact h₂
  have h0_le : (0 : Fin n).val ≤ 2 := Nat.zero_le 2
  have hval₂ : (k - j + (1 + 1)).val = (k - j).val + 2 := by
    simpa only [sub_zero, Fin.val_zero, Nat.sub_zero] using
      val_sub_add_two_of_le_two hn hle₀ h0_le
  rw [hval₂] at hle₂
  have hzero : (k - j).val = 0 := by
    generalize (k - j).val = d at hle₂ ⊢
    omega
  have hsub : k - j = 0 := Fin.ext hzero
  exact hjk (sub_eq_zero.mp hsub).symm

/-- For `4 < n`, if a digital self-map `f` on `cycleGraph n` satisfies the $\Psi$-condition
relative to `cycleRotate n j`, then `f = cycleRotate n j`. -/
theorem DigitalMap.eq_cycleRotate_of_psiAdj {n : ℕ}
    (f : DigitalMap (cycleGraph n) (cycleGraph n)) (hn : 4 < n) {j : Fin n}
    (hpsi : ∀ x₀ x₁ : Fin n, (cycleGraph n).AdjOrEq x₀ x₁ →
      (cycleGraph n).AdjOrEq (cycleRotate n j x₀) (f x₁)) :
    f = cycleRotate n j := by
  obtain ⟨k, rfl⟩ := f.exists_rotate_of_adjOrEq_rotate hn fun i ↦
    by simpa only [cycleRotate_apply] using hpsi i i (adjOrEq_refl (cycleGraph n) i)
  by_contra hne
  have hjk : j ≠ k := fun hEq ↦ hne (hEq ▸ rfl)
  exact not_psiAdj_cycleRotate_of_ne hn hjk hpsi

/-- For `4 < n`, if a finite sequence of digital self-maps `γ` on `cycleGraph n` starts at
`cycleRotate n j` and every consecutive pair satisfies the $\Psi$-condition, then every map in the
sequence equals `cycleRotate n j`. -/
theorem eq_of_psiChain_cycleRotate {n m : ℕ} (hn : 4 < n) {j : Fin n}
    {γ : Fin (m + 1) → DigitalMap (cycleGraph n) (cycleGraph n)}
    (h0 : γ 0 = cycleRotate n j)
    (hstep : ∀ t : Fin m, ∀ x₀ x₁ : Fin n, (cycleGraph n).AdjOrEq x₀ x₁ →
      (cycleGraph n).AdjOrEq (γ t.castSucc x₀) (γ t.succ x₁))
    (t : Fin (m + 1)) :
    γ t = cycleRotate n j := by
  induction t using Fin.induction with
  | zero => exact h0
  | succ t ih =>
      exact (γ t.succ).eq_cycleRotate_of_psiAdj hn fun x₀ x₁ hx ↦ by
        simpa only [ih] using hstep t x₀ x₁ hx

end PsiIsolation

/-! ### 4. Sharpness Witness at `n = 4` -/

section Witnesses

/-- Sharpness witness at `n = 4`: on `cycleGraph 4`, the digital map `![1, 1, 2, 2]` is `1`-step
digitally homotopic to `DigitalMap.id (cycleGraph 4)`, yet is not equal to `cycleRotate 4 j` for
any `j : Fin 4`. -/
theorem not_exists_rotate_of_digitalHomotopic_id_four_witness :
    ∃ f : DigitalMap (cycleGraph 4) (cycleGraph 4),
      (f : Fin 4 → Fin 4) = ![1, 1, 2, 2] ∧
      Nonempty (DigitalHomotopy (cycleGraph 4) (cycleGraph 4) f
        (DigitalMap.id (cycleGraph 4)) 1) ∧
      DigitalHomotopic f (DigitalMap.id (cycleGraph 4)) ∧
      ¬ ∃ j : Fin 4, f = cycleRotate 4 j := by
  let f : DigitalMap (cycleGraph 4) (cycleGraph 4) :=
    { toFun := ![1, 1, 2, 2]
      map_adjOrEq' {a b} hab := by rw [adjOrEq_iff]; revert a b hab; decide }
  have h1 : Nonempty (DigitalHomotopy (cycleGraph 4) (cycleGraph 4) f
      (DigitalMap.id (cycleGraph 4)) 1) := by
    rw [oneStep_iff_adjOrEq]
    intro x
    rw [adjOrEq_iff]
    revert x
    decide
  have hnot : ¬ ∃ j : Fin 4, f = cycleRotate 4 j := by
    rintro ⟨j, hj⟩
    have h0 := DFunLike.congr_fun hj 0
    have h1' := DFunLike.congr_fun hj 1
    clear hj
    revert j h0 h1'
    decide
  exact ⟨f, rfl, h1, ⟨1, h1⟩, hnot⟩

end Witnesses

end SimpleGraph
