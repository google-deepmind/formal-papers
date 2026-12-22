module

public import PaperLib.Combinatorics.HypergraphRegularity.Container
public import PaperLib.Combinatorics.HypergraphRegularity.RadoColumns
public import Mathlib.Data.Fintype.Sets
import PaperLib.Combinatorics.Ramsey.VanDerWaerden
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rado hypergraph, `natAbs_sum_le`, Deuber levels, and lacunary scales. -/

open Finset
open scoped BigOperators

namespace Matrix

public section

/-- The `n₀`-uniform Rado solution hypergraph on `{1, ..., N}`. -/
def radoHypergraph {m₀ n₀ : ℕ} (A : Matrix (Fin m₀) (Fin n₀) ℤ) (N : ℕ) :
    TauCeti.UniformHypergraph n₀ ↥(Icc 1 N) where
  edges := (univ.powersetCard n₀).filter fun e ↦
    ∃ x : Fin n₀ → ↥(Icc 1 N),
      Function.Injective x ∧ univ.image x = e ∧
        A.mulVec (fun j ↦ ((x j).val : ℤ)) = 0
  edge_card := fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Edge membership for `radoHypergraph`. -/
@[simp, grind =]
lemma mem_radoHypergraph_edges {m₀ n₀ : ℕ} (A : Matrix (Fin m₀) (Fin n₀) ℤ) (N : ℕ)
    {e : Finset ↥(Icc 1 N)} :
    e ∈ (radoHypergraph A N).edges ↔
      #e = n₀ ∧ ∃ x : Fin n₀ → ↥(Icc 1 N),
        Function.Injective x ∧ univ.image x = e ∧
          A.mulVec (fun j ↦ ((x j).val : ℤ)) = 0 := by
  simp only [radoHypergraph, mem_filter, mem_powersetCard, subset_univ, true_and]

/-- Upper bound `#(radoHypergraph A N).edges ≤ N ^ (n₀ - m₀)` for full-row-rank `A`. -/
theorem card_radoHypergraph_edges_le {m₀ n₀ : ℕ} (A : Matrix (Fin m₀) (Fin n₀) ℤ)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = m₀) (N : ℕ) :
    #(radoHypergraph A N).edges ≤ N ^ (n₀ - m₀) := by
  classical
  have hfib := coord_fiber_card_le A hrank ∅ N fun j ↦ (notMem_empty _ j.property).elim
  have hr : ((A.map (Int.cast : ℤ → ℚ)).submatrix id
      fun j : {j : Fin n₀ // j ∉ (∅ : Finset (Fin n₀))} ↦ j.val).rank = m₀ :=
    (rank_submatrix (A.map (Int.cast : ℤ → ℚ)) (Equiv.refl _)
      ⟨Subtype.val, fun j ↦ ⟨j, notMem_empty j⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩).trans hrank
  dsimp only at hfib; rw [card_empty, hr, zero_add, Nat.sub_self, Nat.sub_zero] at hfib
  let f (e : Finset ↥(Icc 1 N)) : Fin n₀ → ℕ :=
    if h : e ∈ (radoHypergraph A N).edges then
      fun j ↦ (((mem_radoHypergraph_edges A N).mp h).2.choose j).val
    else 0
  refine (card_le_card_of_injOn f (fun e h ↦ ?_) fun e₁ h₁ e₂ h₂ h ↦ ?_).trans hfib
  · rw [mem_coe] at h ⊢
    simp only [mem_filter, Fintype.mem_piFinset, f, h, ↓reduceDIte]
    exact ⟨fun j ↦ (((mem_radoHypergraph_edges A N).mp h).2.choose j).property,
      ((mem_radoHypergraph_edges A N).mp h).2.choose_spec.2.2,
      fun j ↦ (notMem_empty _ j.property).elim⟩
  · rw [mem_coe] at h₁ h₂
    have c₁ := ((mem_radoHypergraph_edges A N).mp h₁).2.choose_spec
    have c₂ := ((mem_radoHypergraph_edges A N).mp h₂).2.choose_spec
    rw [← c₁.2.1, ← c₂.2.1]; congr 1; ext j
    have hj := congrFun h j; simp only [f, h₁, h₂, ↓reduceDIte] at hj; exact hj

/-- Triangle inequality for `Int.natAbs` over a finite sum. -/
theorem natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s h ih =>
    rw [sum_insert h, sum_insert h]; exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Monochromatic Deuber levels via Gallai--Witt. -/
theorem exists_mono_deuber_levels {p c q : ℕ} (hc : 1 ≤ c) (M₁ : ℕ) :
    ∃ (B P : ℕ), 1 ≤ B ∧ 1 ≤ P ∧
      ∀ (a : Fin M₁ → ℤ) (χ : ℤ → Fin q),
        ∃ (α : Fin M₁ → ℕ) (β : Fin M₁ → Fin M₁ → ℤ) (γ : Fin M₁ → Fin q),
          (∀ k, 1 ≤ α k ∧ α k ≤ B) ∧
          (∀ k j, j ≤ k → β k j = 0) ∧
          (∀ k j, (β k j).natAbs ≤ B) ∧
          let g : Fin M₁ → ℤ := fun k ↦ (α k : ℤ) * a k + ∑ j : Fin M₁, β k j * a j
          ∀ (k : Fin M₁) (lam : Fin M₁ → ℤ),
            (∀ t, t ≤ k → lam t = 0) →
            (∀ t, (lam t).natAbs ≤ p) →
            let v : ℤ := (c : ℤ) * g k + ∑ t : Fin M₁, lam t * g t
            χ v = γ k ∧
            ∃ (μ₀ : ℕ) (μ : Fin M₁ → ℤ),
              1 ≤ μ₀ ∧ μ₀ ≤ P ∧
              (∀ j, j ≤ k → μ j = 0) ∧
              (∀ j, (μ j).natAbs ≤ P) ∧
              v = (c : ℤ) * (μ₀ : ℤ) * a k + ∑ j : Fin M₁, μ j * a j := by
  induction M₁ with
  | zero => exact ⟨1, 1, le_rfl, le_rfl, fun _ _ ↦
      ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun k ↦ k.elim0,
       fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩⟩
  | succ M ih =>
    obtain ⟨B₁, P₁, _, _, hIH⟩ := ih
    let R := (M + 1) * p * B₁ + 1
    let F := Fintype.piFinset fun _ : Fin M ↦ Iic (2 * R)
    have hF (v : Fin M → ℕ) (h : ∀ j, v j ≤ 2 * R) : v ∈ F :=
      Fintype.mem_piFinset.mpr fun j ↦ mem_Iic.mpr (h j)
    obtain ⟨W, hW, hGW⟩ := Combinatorics.exists_fin_mono_homothetic_copy (κ := Fin q) M F
    refine ⟨max W (c * W * B₁), max (c * W) (c * W * P₁), hW.trans (le_max_left _ _),
      (Nat.mul_le_mul hc hW).trans (le_max_left _ _), fun a χ ↦ ?_⟩
    obtain ⟨u, s₀, γ₀, hs₀, hGW⟩ := hGW fun ν ↦
      χ ((c : ℤ) * a 0 + ∑ j : Fin M, ((c * (ν j).val : ℕ) : ℤ) * a j.succ)
    let s := if 0 < M then s₀ else 1
    have hs1 : 1 ≤ s := by dsimp only [s]; split_ifs <;> omega
    have hsW : s ≤ W := by
      dsimp only [s]; split_ifs with h
      · have := (hGW (fun _ ↦ 1) (hF _ fun _ ↦ by omega)).1 ⟨0, h⟩; omega
      · exact hW
    have hcs1 : 1 ≤ c * s := Nat.mul_le_mul hc hs1
    have hcs : c * s ≤ c * W := Nat.mul_le_mul_left c hsW
    have hsh (j : Fin M) : u j + s * R < W := by
      simpa [s, Nat.zero_lt_of_lt j.isLt] using (hGW (fun _ ↦ R) (hF _ fun _ ↦ by omega)).1 j
    let a' (j : Fin M) : ℤ := ((c * s : ℕ) : ℤ) * a j.succ
    obtain ⟨α', β', γ', hα', hβ0, hβa, hIH⟩ := hIH a' χ
    let α : Fin (M + 1) → ℕ := Fin.cases 1 fun k ↦ c * s * α' k
    let β : Fin (M + 1) → Fin (M + 1) → ℤ :=
      Fin.cases (Fin.cases 0 fun j ↦ ((u j + s * R : ℕ) : ℤ))
        fun k ↦ Fin.cases 0 fun j ↦ ((c * s : ℕ) : ℤ) * β' k j
    refine ⟨α, β, Fin.cases γ₀ γ',
      Fin.cases ⟨le_rfl, hW.trans (le_max_left _ _)⟩ fun k ↦
        ⟨Nat.mul_le_mul hcs1 (hα' k).1,
         (Nat.mul_le_mul hcs (hα' k).2).trans (le_max_right _ _)⟩,
      Fin.cases (Fin.cases (fun _ ↦ rfl) fun j h ↦ absurd h (Fin.succ_pos j).not_ge)
        fun k ↦ Fin.cases (fun _ ↦ rfl) fun j h ↦ by
          simp [β, hβ0 k j (Fin.succ_le_succ_iff.mp h)],
      Fin.cases (Fin.cases (by simp [β]) fun j ↦ by
          simp only [β, Fin.cases_zero, Fin.cases_succ, Int.natAbs_natCast]
          exact (hsh j).le.trans (le_max_left _ _))
        fun k ↦ Fin.cases (by simp [β]) fun j ↦ by
          simp only [β, Fin.cases_succ, Int.natAbs_mul, Int.natAbs_natCast]
          exact (Nat.mul_le_mul hcs (hβa k j)).trans (le_max_right _ _),
      ?_⟩
    dsimp only
    let g (k : Fin (M + 1)) : ℤ := (α k : ℤ) * a k + ∑ j, β k j * a j
    let g' (k : Fin M) : ℤ := (α' k : ℤ) * a' k + ∑ j, β' k j * a' j
    have hgs (k : Fin M) : g k.succ = g' k := by
      simp only [g, g', α, β, a', Fin.cases_succ, Fin.sum_univ_succ, Fin.cases_zero,
        zero_mul, zero_add, Nat.cast_mul]
      congr 1; · ring
      · exact sum_congr rfl fun _ _ ↦ by ring
    intro k l hl0 hla
    refine Fin.cases (fun hl0 ↦ ?_) (fun k' hls ↦ ?_) k hl0
    · let w (j : Fin M) : ℤ := l j.succ * α' j + ∑ t, l t.succ * β' t j
      have hw (j : Fin M) : (w j).natAbs < R := by
        have h1 : (l j.succ * α' j).natAbs ≤ p * B₁ := by
          simpa [Int.natAbs_mul] using Nat.mul_le_mul (hla j.succ) (hα' j).2
        have h2 : (∑ t, l t.succ * β' t j).natAbs ≤ M * (p * B₁) :=
          (natAbs_sum_le _ _).trans <| (sum_le_sum fun t _ ↦ by
            simpa [Int.natAbs_mul] using Nat.mul_le_mul (hla t.succ) (hβa t j)).trans_eq (by simp)
        have := (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 h2)
        dsimp only [w, R]; nlinarith
      let ν (j : Fin M) : ℕ := (w j + R).toNat
      have hν (j : Fin M) : (ν j : ℤ) = w j + R := by have := hw j; dsimp only [ν]; omega
      obtain ⟨hbd, hcol⟩ := hGW ν (hF _ fun j ↦ by have := hw j; dsimp only [ν]; omega)
      have hv : (c : ℤ) * g 0 + ∑ t, l t * g t =
          c * a 0 + ∑ j : Fin M, ((c * (u j + s * ν j) : ℕ) : ℤ) * a j.succ := by
        rw [show ∑ t, l t * g t = ∑ j : Fin M, w j * a' j by
          rw [Fin.sum_univ_succ, hl0 0 le_rfl, zero_mul, zero_add]
          simp_rw [hgs, g', mul_add, mul_sum, sum_add_distrib]
          rw [sum_comm, ← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ ?_
          simp only [w, add_mul, sum_mul]; congr 1; · ring
          · exact sum_congr rfl fun _ _ ↦ by ring]
        simp only [g, α, β, Fin.cases_zero, Fin.sum_univ_succ, Fin.cases_succ, Nat.cast_one,
          one_mul, zero_mul, zero_add, mul_add, mul_sum, add_assoc, ← sum_add_distrib]
        congr 1; refine sum_congr rfl fun j _ ↦ ?_
        have h := hν j; simp only [a', Nat.cast_mul, Nat.cast_add]
        linear_combination (c : ℤ) * (s : ℤ) * a j.succ * (-h)
      refine ⟨by
          rw [hv, Fin.cases_zero]; convert hcol using 2; congr 1
          exact sum_congr rfl fun j _ ↦ by simp [s, Nat.zero_lt_of_lt j.isLt],
        1, Fin.cases 0 fun j ↦ ((c * (u j + s * ν j) : ℕ) : ℤ),
        le_rfl, (Nat.mul_le_mul hc hW).trans (le_max_left _ _),
        Fin.cases (fun _ ↦ rfl) fun j h ↦ absurd h (Fin.succ_pos j).not_ge,
        Fin.cases (by simp) fun j ↦ by
          have : u j + s * ν j < W := by simpa [s, Nat.zero_lt_of_lt j.isLt] using hbd j
          simp only [Fin.cases_succ, Int.natAbs_natCast]
          exact (Nat.mul_le_mul_left c this.le).trans (le_max_left _ _),
        by rw [hv, Fin.sum_univ_succ]; simp⟩
    · obtain ⟨hχ', μ₀, μ, h1, h2, h3, h4, hv'⟩ := hIH k' (fun t ↦ l t.succ)
        (fun t ht ↦ hls t.succ (Fin.succ_le_succ_iff.mpr ht)) fun t ↦ hla t.succ
      have hv : (c : ℤ) * g k'.succ + ∑ t, l t * g t = c * g' k' + ∑ t, l t.succ * g' t := by
        rw [hgs, Fin.sum_univ_succ, hls 0 (Fin.zero_le _), zero_mul, zero_add]; simp_rw [hgs]
      refine ⟨hv ▸ hχ', c * s * μ₀, Fin.cases 0 fun j ↦ ((c * s : ℕ) : ℤ) * μ j,
        Nat.mul_le_mul hcs1 h1, (Nat.mul_le_mul hcs h2).trans (le_max_right _ _),
        Fin.cases (fun _ ↦ rfl) fun j h ↦ by simp [h3 j (Fin.succ_le_succ_iff.mp h)],
        Fin.cases (by simp) fun j ↦ by
          simpa [Int.natAbs_mul] using (Nat.mul_le_mul hcs (h4 j)).trans (le_max_right _ _),
        by rw [hv, hv', Fin.sum_univ_succ]
           simp only [a', Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, Nat.cast_mul]
           congr 1; · ring
           · exact sum_congr rfl fun _ _ ↦ by ring⟩

/-- Geometric lacunary scale `k ↦ base * Q ^ k`. -/
def lacunaryScale (base Q : ℕ) : ℕ → ℕ
  | 0 => base
  | k + 1 => Q * lacunaryScale base Q k

/-- Base case of `lacunaryScale`. -/
@[simp, grind =]
lemma lacunaryScale_zero (base Q : ℕ) : lacunaryScale base Q 0 = base := by rfl

/-- Step equation of `lacunaryScale`. -/
@[simp, grind =]
lemma lacunaryScale_succ (base Q k : ℕ) :
    lacunaryScale base Q (k + 1) = Q * lacunaryScale base Q k := by rfl

/-- Positivity of `lacunaryScale`. -/
lemma lacunaryScale_pos {base Q : ℕ} (hb : 1 ≤ base) (hQ : 1 ≤ Q) :
    ∀ k, 1 ≤ lacunaryScale base Q k
  | 0 => hb
  | k + 1 => Nat.mul_le_mul hQ (lacunaryScale_pos hb hQ k)

/-- Monotonicity of `lacunaryScale`. -/
lemma lacunaryScale_mono {base Q : ℕ} (hQ : 1 ≤ Q) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    lacunaryScale base Q k₁ ≤ lacunaryScale base Q k₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_mul_of_pos_left _ hQ)

/-- Strict-step separation for `lacunaryScale`. -/
lemma lacunaryScale_step_le {base Q : ℕ} (hQ : 1 ≤ Q) {k₁ k₂ : ℕ} (h : k₁ < k₂) :
    Q * lacunaryScale base Q k₁ ≤ lacunaryScale base Q k₂ :=
  lacunaryScale_mono hQ h

end

end Matrix
