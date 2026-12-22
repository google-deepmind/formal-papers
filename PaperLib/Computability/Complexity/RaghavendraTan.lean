module

public import PaperLib.Combinatorics.InternalPartition.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import PaperLib.Computability.Complexity.SharpP
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Raghavendra--Tan Randomized Approximation for Minimum Bisection

Formalizes the canonical `(0, 1)`-matrix tape encoding of finite simple graphs
`SimpleGraph (Fin n)`, a total rebalancing bitstring codec for balanced vertex bisections
(`SimpleGraph.IsBisection`), unconditional polynomial-time base-case and `K₄` sharpness theorems
under standard Lean axioms, and the Raghavendra--Tan (SODA 2012) randomized polynomial-time
approximation megatheorem for the Minimum Bisection problem together with its bundled interface and
edge-fraction corollary.

## Main declarations

- **Graph encoding and balanced bisection codec**:
  `PaperLib.Computability.simpleGraphToZeroOneMat`,
  `PaperLib.Computability.encodeSimpleGraphFin`,
  `PaperLib.Computability.decodeBisectionLeft`, `PaperLib.Computability.decodeBisectionRight`,
  `PaperLib.Computability.encodeBisection`, `PaperLib.Computability.isBisection_decodeBisection`,
  `PaperLib.Computability.decodeBisectionLeft_encodeBisection`,
  `PaperLib.Computability.decodeBisectionRight_encodeBisection`.
- **Unconditional bounds, base case, and `K₄` sharpness under standard Lean axioms**:
  `PaperLib.Computability.interedges_card_le_edgeFinset_card`,
  `PaperLib.Computability.exists_polyTime_bisection_of_one_le_delta`,
  `PaperLib.Computability.card_edgeFinset_top_fin4`,
  `PaperLib.Computability.card_interedges_top_fin4_of_isBisection`,
  `PaperLib.Computability.not_bisection_bound_without_existence_hypothesis`,
  `PaperLib.Computability.not_bisection_bound_without_sqrt_eps_term`.
- **Raghavendra--Tan Minimum Bisection megatheorem and corollaries**:
  `PaperLib.Computability.raghavendra_tan_minBisection`,
  `PaperLib.Computability.RaghavendraTanApproximation`,
  `PaperLib.Computability.raghavendraTanApproximation`,
  `PaperLib.Computability.raghavendra_tan_minBisection_edge_fraction`.

## References

* Vydhourie Thiyageswaran, Alex Kokot, Jennifer Brennan, Marina Meilă, Christina Lee Yu, et al.,
  *Optimal Design under Interference, Homophily, and Robustness Trade-offs*, arXiv:2601.17145
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability

open _root_.Computability Turing

/-! ### Section 1: Graph-to-`ZeroOneMat` Encoding and Balanced Bisection Codec -/

/-- Canonical `(0, 1)`-adjacency-matrix representation of a finite simple graph
`G : SimpleGraph (Fin n)` as an element of `ZeroOneMat`. -/
def simpleGraphToZeroOneMat (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ZeroOneMat :=
  ⟨n, Matrix.of fun i j ↦ decide (G.Adj i j)⟩

/-- Definitional unfolding of `PaperLib.Computability.simpleGraphToZeroOneMat`. -/
lemma simpleGraphToZeroOneMat_def (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    simpleGraphToZeroOneMat n G = ⟨n, Matrix.of fun i j ↦ decide (G.Adj i j)⟩ := by
  rw [simpleGraphToZeroOneMat]

@[simp, grind =]
lemma simpleGraphToZeroOneMat_fst (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (simpleGraphToZeroOneMat n G).1 = n := by
  rw [simpleGraphToZeroOneMat_def]

/-- `simpleGraphToZeroOneMat n G` is independent of the `DecidableRel G.Adj` instance. -/
theorem simpleGraphToZeroOneMat_congr (n : ℕ) (G : SimpleGraph (Fin n))
    (d₁ d₂ : DecidableRel G.Adj) :
    @simpleGraphToZeroOneMat n G d₁ = @simpleGraphToZeroOneMat n G d₂ := by
  dsimp only [simpleGraphToZeroOneMat]
  refine ZeroOneMat.ext rfl fun i j ↦ ?_
  simp only [Matrix.of_apply, Fin.cast_refl, id_eq, decide_eq_decide]

/-- Two simple graphs on `Fin n` with the same `ZeroOneMat` representation are equal. -/
theorem eq_of_simpleGraphToZeroOneMat_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : simpleGraphToZeroOneMat n G₁ = simpleGraphToZeroOneMat n G₂) : G₁ = G₂ := by
  ext i j
  rw [simpleGraphToZeroOneMat_def, simpleGraphToZeroOneMat_def] at h
  have hij : (Matrix.of fun a b : Fin n ↦ decide (G₁.Adj a b)) i j =
      (Matrix.of fun a b : Fin n ↦ decide (G₂.Adj a b)) i j := by
    have h2 := Sigma.mk.inj h
    rw [heq_iff_eq.mp h2.2]
  simpa only [Matrix.of_apply, decide_eq_decide] using hij

/-- Canonical tape encoding of `G : SimpleGraph (Fin n)` into `List (Bool ⊕ Unit)` via
`encodeZeroOneMatrix (simpleGraphToZeroOneMat n G)`. -/
def encodeSimpleGraphFin (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Bool ⊕ Unit) :=
  encodeZeroOneMatrix (simpleGraphToZeroOneMat n G)

/-- Definitional unfolding of `PaperLib.Computability.encodeSimpleGraphFin`. -/
lemma encodeSimpleGraphFin_def (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    encodeSimpleGraphFin n G = encodeZeroOneMatrix (simpleGraphToZeroOneMat n G) := by
  rw [encodeSimpleGraphFin]

@[simp, grind =]
lemma length_encodeSimpleGraphFin (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (encodeSimpleGraphFin n G).length = n + n * n := by
  simp [encodeSimpleGraphFin_def]

/-- `encodeSimpleGraphFin n G` is independent of the `DecidableRel G.Adj` instance. -/
theorem encodeSimpleGraphFin_congr (n : ℕ) (G : SimpleGraph (Fin n))
    (d₁ d₂ : DecidableRel G.Adj) :
    @encodeSimpleGraphFin n G d₁ = @encodeSimpleGraphFin n G d₂ := by
  rw [encodeSimpleGraphFin_def, encodeSimpleGraphFin_def,
    simpleGraphToZeroOneMat_congr n G d₁ d₂]

/-- `encodeSimpleGraphFin` is injective across simple graphs on `Fin n`. -/
theorem eq_of_encodeSimpleGraphFin_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : encodeSimpleGraphFin n G₁ = encodeSimpleGraphFin n G₂) : G₁ = G₂ :=
  eq_of_simpleGraphToZeroOneMat_eq (encodeZeroOneMatrix_injective h)

/-- Total rebalancing decoder extracting the left shore `A ⊆ Fin n` of a bisection from a
candidate bitstring `L : List Bool`. When `L.length = n` and the indicator subset `raw` of `L`
satisfies `|raw.card - (n - raw.card)| ≤ 1`, returns `raw`; otherwise returns the canonical lower
half `{i : Fin n | i.1 < n / 2}`. -/
def decodeBisectionLeft (n : ℕ) (L : List Bool) : Finset (Fin n) :=
  let raw : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ L.getD i.val false
  if L.length = n ∧ raw.card ≤ (n - raw.card) + 1 ∧ (n - raw.card) ≤ raw.card + 1 then
    raw
  else
    Finset.univ.filter fun i : Fin n ↦ i.val < n / 2

/-- Definitional unfolding of `PaperLib.Computability.decodeBisectionLeft`. -/
lemma decodeBisectionLeft_def (n : ℕ) (L : List Bool) :
    decodeBisectionLeft n L =
      (let raw : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ L.getD i.val false
       if L.length = n ∧ raw.card ≤ (n - raw.card) + 1 ∧ (n - raw.card) ≤ raw.card + 1 then
         raw
       else
         Finset.univ.filter fun i : Fin n ↦ i.val < n / 2) := by
  rw [decodeBisectionLeft]

/-- Total rebalancing decoder extracting the complementary right shore
`Finset.univ \ decodeBisectionLeft n L` of a bisection on `Fin n`. -/
def decodeBisectionRight (n : ℕ) (L : List Bool) : Finset (Fin n) :=
  Finset.univ \ decodeBisectionLeft n L

/-- Definitional unfolding of `PaperLib.Computability.decodeBisectionRight`. -/
lemma decodeBisectionRight_def (n : ℕ) (L : List Bool) :
    decodeBisectionRight n L = Finset.univ \ decodeBisectionLeft n L := by
  rw [decodeBisectionRight]

/-- Canonical length-`n` indicator bitstring encoding the left shore `A : Finset (Fin n)` of a
bisection. -/
def encodeBisection (n : ℕ) (A : Finset (Fin n)) : List Bool :=
  (List.finRange n).map fun i ↦ decide (i ∈ A)

/-- Definitional unfolding of `PaperLib.Computability.encodeBisection`. -/
lemma encodeBisection_def (n : ℕ) (A : Finset (Fin n)) :
    encodeBisection n A = (List.finRange n).map fun i ↦ decide (i ∈ A) := by
  rw [encodeBisection]

@[simp, grind =]
lemma length_encodeBisection (n : ℕ) (A : Finset (Fin n)) :
    (encodeBisection n A).length = n := by
  simp [encodeBisection_def]

private lemma card_filter_lt_div_two (n : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < n / 2).card = n / 2 := by
  calc (Finset.univ.filter fun i : Fin n ↦ i.val < n / 2).card
      = (Finset.univ : Finset (Fin (n / 2))).card :=
        Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.div_le_self n 2)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    _ = n / 2 := Finset.card_fin _

/-- The decoded pair `(decodeBisectionLeft n L, decodeBisectionRight n L)` is a valid
`SimpleGraph.IsBisection` on `Fin n` for every `n : ℕ` and every bitstring `L : List Bool`. -/
theorem isBisection_decodeBisection (n : ℕ) (L : List Bool) :
    SimpleGraph.IsBisection (decodeBisectionLeft n L) (decodeBisectionRight n L) := by
  rw [SimpleGraph.isBisection_iff]
  have hdisj : Disjoint (decodeBisectionLeft n L) (decodeBisectionRight n L) := by
    rw [decodeBisectionRight_def]
    exact Finset.disjoint_sdiff
  have hcov : ∀ v : Fin n, v ∈ decodeBisectionLeft n L ∨ v ∈ decodeBisectionRight n L := by
    intro v
    by_cases hv : v ∈ decodeBisectionLeft n L
    · exact Or.inl hv
    · exact Or.inr (by
        rw [decodeBisectionRight_def]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
  have hsum : (decodeBisectionLeft n L).card + (decodeBisectionRight n L).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : decodeBisectionLeft n L ∪ decodeBisectionRight n L = Finset.univ := by
      ext v; simpa using hcov v
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  refine ⟨hdisj, hcov, ?_⟩
  have hcard : (decodeBisectionLeft n L).card ≤ (n - (decodeBisectionLeft n L).card) + 1 ∧
      (n - (decodeBisectionLeft n L).card) ≤ (decodeBisectionLeft n L).card + 1 := by
    rw [decodeBisectionLeft_def]
    dsimp only
    split_ifs with h
    · exact ⟨h.2.1, h.2.2⟩
    · rw [card_filter_lt_div_two]
      omega
  omega

/-- Round-trip left-shore recovery: for every balanced bisection `(A, B)` on `Fin n`,
`decodeBisectionLeft n (encodeBisection n A) = A`. -/
theorem decodeBisectionLeft_encodeBisection {n : ℕ} {A B : Finset (Fin n)}
    (hAB : SimpleGraph.IsBisection A B) :
    decodeBisectionLeft n (encodeBisection n A) = A := by
  have hraw : (Finset.univ.filter fun i : Fin n ↦
      (encodeBisection n A).getD i.val false = true) = A := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, encodeBisection_def]
    have hi : i.val < ((List.finRange n).map fun j ↦ decide (j ∈ A)).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      List.getElem_map, List.getElem_finRange]
    simp only [Fin.cast_mk, Fin.eta, decide_eq_true_iff]
  have hsum : A.card + B.card = n := by
    simpa [Fintype.card_fin] using hAB.card_add_card
  have hbal := (SimpleGraph.isBisection_iff.mp hAB).2.2
  rw [decodeBisectionLeft_def]
  dsimp only
  rw [hraw]
  exact ite_eq_left_iff.mpr fun hnot ↦
    False.elim (hnot ⟨length_encodeBisection n A, by omega, by omega⟩)

/-- Round-trip right-shore recovery: for every balanced bisection `(A, B)` on `Fin n`,
`decodeBisectionRight n (encodeBisection n A) = B`. -/
theorem decodeBisectionRight_encodeBisection {n : ℕ} {A B : Finset (Fin n)}
    (hAB : SimpleGraph.IsBisection A B) :
    decodeBisectionRight n (encodeBisection n A) = B := by
  rw [decodeBisectionRight_def, decodeBisectionLeft_encodeBisection hAB]
  rcases SimpleGraph.isBisection_iff.mp hAB with ⟨hdisj, hcov, _⟩
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact ⟨fun hnotA ↦ (hcov i).resolve_left hnotA,
    fun hiB hiA ↦ Finset.disjoint_left.mp hdisj hiA hiB⟩

/-! ### Section 2: Base Case (`1 ≤ δ`) and `K₄` Sharpness Under Standard Lean Axioms -/

/-- For any disjoint vertex subsets `A` and `B` of a finite simple graph `G`, the number of
edges crossing `(A, B)` is at most the total number of edges `G.edgeFinset.card`. -/
theorem interedges_card_le_edgeFinset_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B) :
    (G.interedges A B).card ≤ G.edgeFinset.card := by
  classical
  refine Finset.card_le_card_of_injOn (fun p : V × V ↦ s(p.1, p.2)) ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, SimpleGraph.mem_interedges_iff] at hp
    exact SimpleGraph.mem_edgeFinset.mpr hp.2.2
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, SimpleGraph.mem_interedges_iff] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h12, _⟩
    · exact Prod.ext h1 h2
    · exact False.elim (Finset.disjoint_left.mp hAB hp₁.1 (h12 ▸ hp₂.2.1))

/-- **Unconditional base case (`1 ≤ δ`) under standard Lean axioms**: whenever `0 ≤ C` and
`1 ≤ δ`, the constant polynomial-time algorithm `fun _ ↦ []` runs in deterministic polynomial time
via `Turing.constComputableInPolyTime` and outputs on every `G : SimpleGraph (Fin n)`, every
`ε ≥ 0`, and every coin tape a valid bisection cutting at most
`(C * Real.sqrt ε + δ) * G.edgeFinset.card` edges. -/
theorem exists_polyTime_bisection_of_one_le_delta {C δ : ℝ} (hC : 0 ≤ C) (hδ : 1 ≤ δ) :
    ∃ alg : ZeroOneMat × List Bool → List Bool,
      ComputableInPolyTime
        (encodeProdList encodeZeroOneMatrix (id : List Bool → List Bool))
        (id : List Bool → List Bool) alg ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] ⦃ε : ℝ⦄,
        0 ≤ ε →
        ∀ coins : List Bool,
          let out := alg (simpleGraphToZeroOneMat n G, coins)
          SimpleGraph.IsBisection (decodeBisectionLeft n out)
            (decodeBisectionRight n out) ∧
          ((G.interedges (decodeBisectionLeft n out)
            (decodeBisectionRight n out)).card : ℝ) ≤
            (C * Real.sqrt ε + δ) * (G.edgeFinset.card : ℝ) := by
  refine ⟨fun _ ↦ [],
    computableInPolyTime_iff.mpr
      ⟨constComputableInPolyTime
        (encodeProdList encodeZeroOneMatrix (id : List Bool → List Bool))
        (id : List Bool → List Bool) []⟩,
    fun n G _ ε _ coins ↦ ?_⟩
  have hbis : SimpleGraph.IsBisection (decodeBisectionLeft n []) (decodeBisectionRight n []) :=
    isBisection_decodeBisection n []
  refine ⟨hbis, ?_⟩
  have hcard : ((G.interedges (decodeBisectionLeft n [])
      (decodeBisectionRight n [])).card : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
    exact_mod_cast interedges_card_le_edgeFinset_card G hbis.1
  have hfac : (1 : ℝ) ≤ C * Real.sqrt ε + δ := by
    have hnn : 0 ≤ C * Real.sqrt ε := mul_nonneg hC (Real.sqrt_nonneg ε)
    linarith
  have hedge_nn : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
  calc ((G.interedges (decodeBisectionLeft n []) (decodeBisectionRight n [])).card : ℝ)
      ≤ 1 * (G.edgeFinset.card : ℝ) := by simpa only [one_mul] using hcard
    _ ≤ (C * Real.sqrt ε + δ) * (G.edgeFinset.card : ℝ) :=
        mul_le_mul_of_nonneg_right hfac hedge_nn

/-- The complete graph `K₄ = (⊤ : SimpleGraph (Fin 4))` has exactly `6` edges. -/
theorem card_edgeFinset_top_fin4 : ((⊤ : SimpleGraph (Fin 4)).edgeFinset).card = 6 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

/-- Every balanced bisection `(A, B)` of `K₄ = (⊤ : SimpleGraph (Fin 4))` cuts exactly `4`
edges. -/
theorem card_interedges_top_fin4_of_isBisection {A B : Finset (Fin 4)}
    (hAB : SimpleGraph.IsBisection A B) :
    ((⊤ : SimpleGraph (Fin 4)).interedges A B).card = 4 := by
  have hsum : A.card + B.card = 4 := by
    simpa [Fintype.card_fin] using hAB.card_add_card
  rcases SimpleGraph.isBisection_iff.mp hAB with ⟨hdisj, _, hAB1, hBA1⟩
  have hA2 : A.card = 2 := by omega
  have hB2 : B.card = 2 := by omega
  have heq : (⊤ : SimpleGraph (Fin 4)).interedges A B = A ×ˢ B := by
    ext p
    rw [SimpleGraph.mem_interedges_iff, Finset.mem_product]
    refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hp1, hp2⟩ ↦ ⟨hp1, hp2, ?_⟩⟩
    rw [SimpleGraph.top_adj]
    intro heq_p
    rw [heq_p] at hp1
    exact Finset.disjoint_left.mp hdisj hp1 hp2
  rw [heq, Finset.card_product, hA2, hB2]

/-- **Sharpness of the `ε`-bisection existence hypothesis**: dropping the assumption that `G`
admits a bisection of size at most `ε * G.edgeFinset.card` falsifies the conclusion on `K₄` at
`ε = 0` and `δ = 1 / 2`, where `(C * √0 + 1 / 2) * 6 = 3 < 4` while every bisection of `K₄` cuts
`4` edges. -/
theorem not_bisection_bound_without_existence_hypothesis :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ ⦃δ : ℝ⦄, 0 < δ →
      ∃ (r : Polynomial ℕ) (alg : ZeroOneMat × List Bool → List Bool),
        ComputableInPolyTime
          (encodeProdList encodeZeroOneMatrix (id : List Bool → List Bool))
          (id : List Bool → List Bool) alg ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] ⦃ε : ℝ⦄,
          0 ≤ ε →
          let m := r.eval (encodeSimpleGraphFin n G).length
          2 * 2 ^ m ≤ 3 * (Finset.univ.filter fun coins : Fin m → Bool ↦
            let out := alg (simpleGraphToZeroOneMat n G, List.ofFn coins)
            ((G.interedges (decodeBisectionLeft n out)
              (decodeBisectionRight n out)).card : ℝ) ≤
              (C * Real.sqrt ε + δ) * (G.edgeFinset.card : ℝ)).card := by
  rintro ⟨C, _, hδ⟩
  obtain ⟨r, alg, _, halg⟩ := hδ (by norm_num : (0 : ℝ) < 1 / 2)
  have hbound := halg 4 (⊤ : SimpleGraph (Fin 4)) (by norm_num : (0 : ℝ) ≤ 0)
  dsimp only at hbound
  have hpos : 0 < (Finset.univ.filter fun coins :
      Fin (r.eval (encodeSimpleGraphFin 4 (⊤ : SimpleGraph (Fin 4))).length) → Bool ↦
      let out := alg (simpleGraphToZeroOneMat 4 (⊤ : SimpleGraph (Fin 4)), List.ofFn coins)
      (((⊤ : SimpleGraph (Fin 4)).interedges (decodeBisectionLeft 4 out)
        (decodeBisectionRight 4 out)).card : ℝ) ≤
        (C * Real.sqrt 0 + 1 / 2) *
          (((⊤ : SimpleGraph (Fin 4)).edgeFinset).card : ℝ)).card := by
    have h2 : 0 < 2 ^ r.eval (encodeSimpleGraphFin 4 (⊤ : SimpleGraph (Fin 4))).length :=
      Nat.two_pow_pos _
    by_contra h0
    simp only [Nat.not_lt, Nat.le_zero] at h0
    rw [h0, mul_zero] at hbound
    omega
  obtain ⟨coins, hcoins⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hcoins
  have hle := hcoins.2
  dsimp only at hle
  set out := alg (simpleGraphToZeroOneMat 4 (⊤ : SimpleGraph (Fin 4)), List.ofFn coins)
  have hcut : (((⊤ : SimpleGraph (Fin 4)).interedges (decodeBisectionLeft 4 out)
      (decodeBisectionRight 4 out)).card : ℝ) = 4 := by
    exact_mod_cast card_interedges_top_fin4_of_isBisection (isBisection_decodeBisection 4 out)
  have hedge : (((⊤ : SimpleGraph (Fin 4)).edgeFinset).card : ℝ) = 6 := by
    exact_mod_cast card_edgeFinset_top_fin4
  rw [hcut, hedge, Real.sqrt_zero, mul_zero, zero_add] at hle
  linarith

/-- **Sharpness of the `C * Real.sqrt ε` approximation term**: replacing `C * Real.sqrt ε + δ` by
`δ` alone (`C = 0`) falsifies the theorem on `K₄` at `ε = 2 / 3` and `δ = 1 / 2`, since `K₄`
admits a bisection cutting `4 = (2 / 3) * 6` edges while every bisection of `K₄` cuts
`4 > (1 / 2) * 6 = 3` edges. -/
theorem not_bisection_bound_without_sqrt_eps_term :
    ¬ ∀ ⦃δ : ℝ⦄, 0 < δ →
      ∃ (r : Polynomial ℕ) (alg : ZeroOneMat × List Bool → List Bool),
        ComputableInPolyTime
          (encodeProdList encodeZeroOneMatrix (id : List Bool → List Bool))
          (id : List Bool → List Bool) alg ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] ⦃ε : ℝ⦄,
          0 ≤ ε →
          (∃ A B : Finset (Fin n), SimpleGraph.IsBisection A B ∧
            ((G.interedges A B).card : ℝ) ≤ ε * (G.edgeFinset.card : ℝ)) →
          let m := r.eval (encodeSimpleGraphFin n G).length
          2 * 2 ^ m ≤ 3 * (Finset.univ.filter fun coins : Fin m → Bool ↦
            let out := alg (simpleGraphToZeroOneMat n G, List.ofFn coins)
            ((G.interedges (decodeBisectionLeft n out)
              (decodeBisectionRight n out)).card : ℝ) ≤
              δ * (G.edgeFinset.card : ℝ)).card := by
  intro h
  obtain ⟨r, alg, _, halg⟩ := h (by norm_num : (0 : ℝ) < 1 / 2)
  have hex : ∃ A B : Finset (Fin 4), SimpleGraph.IsBisection A B ∧
      (((⊤ : SimpleGraph (Fin 4)).interedges A B).card : ℝ) ≤
        (2 / 3 : ℝ) * (((⊤ : SimpleGraph (Fin 4)).edgeFinset).card : ℝ) := by
    obtain ⟨A, B, hAB⟩ := SimpleGraph.exists_isBisection (V := Fin 4)
    refine ⟨A, B, hAB, ?_⟩
    have hcut : (((⊤ : SimpleGraph (Fin 4)).interedges A B).card : ℝ) = 4 := by
      exact_mod_cast card_interedges_top_fin4_of_isBisection hAB
    have hedge : (((⊤ : SimpleGraph (Fin 4)).edgeFinset).card : ℝ) = 6 := by
      exact_mod_cast card_edgeFinset_top_fin4
    rw [hcut, hedge]
    norm_num
  have hbound := halg 4 (⊤ : SimpleGraph (Fin 4)) (by norm_num : (0 : ℝ) ≤ 2 / 3) hex
  dsimp only at hbound
  have hpos : 0 < (Finset.univ.filter fun coins :
      Fin (r.eval (encodeSimpleGraphFin 4 (⊤ : SimpleGraph (Fin 4))).length) → Bool ↦
      let out := alg (simpleGraphToZeroOneMat 4 (⊤ : SimpleGraph (Fin 4)), List.ofFn coins)
      (((⊤ : SimpleGraph (Fin 4)).interedges (decodeBisectionLeft 4 out)
        (decodeBisectionRight 4 out)).card : ℝ) ≤
        (1 / 2 : ℝ) * (((⊤ : SimpleGraph (Fin 4)).edgeFinset).card : ℝ)).card := by
    have h2 : 0 < 2 ^ r.eval (encodeSimpleGraphFin 4 (⊤ : SimpleGraph (Fin 4))).length :=
      Nat.two_pow_pos _
    by_contra h0
    simp only [Nat.not_lt, Nat.le_zero] at h0
    rw [h0, mul_zero] at hbound
    omega
  obtain ⟨coins, hcoins⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hcoins
  have hle := hcoins.2
  dsimp only at hle
  set out := alg (simpleGraphToZeroOneMat 4 (⊤ : SimpleGraph (Fin 4)), List.ofFn coins)
  have hcut : (((⊤ : SimpleGraph (Fin 4)).interedges (decodeBisectionLeft 4 out)
      (decodeBisectionRight 4 out)).card : ℝ) = 4 := by
    exact_mod_cast card_interedges_top_fin4_of_isBisection (isBisection_decodeBisection 4 out)
  have hedge : (((⊤ : SimpleGraph (Fin 4)).edgeFinset).card : ℝ) = 6 := by
    exact_mod_cast card_edgeFinset_top_fin4
  rw [hcut, hedge] at hle
  linarith

/-! ### Section 3: Raghavendra--Tan Minimum Bisection Megatheorem -/

/-- **Raghavendra--Tan Randomized Polynomial-Time Minimum Bisection Approximation**
(P. Raghavendra and N. Tan 2012, "Approximating CSPs with Global Cardinality Constraints Using SDP
Hierarchies", *Proc. 23rd Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2012)*,
pp. 373--387):

There exists an absolute constant `C > 0` such that for every additive slack `δ > 0`, there exist
a coin-length polynomial `r : Polynomial ℕ` and a deterministic polynomial-time algorithm
`alg : ZeroOneMat × List Bool → List Bool` (under
`encodeProdList encodeZeroOneMatrix (id : List Bool → List Bool)`) with the property that for
every `n : ℕ`, every simple graph `G : SimpleGraph (Fin n)`, and every `ε ≥ 0`, if `G` admits a
balanced bisection `(A, B)` cutting at most `ε * G.edgeFinset.card` edges, then with uniform coin
probability at least `2 / 3` over `coins : Fin (r.eval (encodeSimpleGraphFin n G).length) → Bool`,
the decoded balanced bisection `(decodeBisectionLeft n out, decodeBisectionRight n out)` cuts at
most `(C * Real.sqrt ε + δ) * G.edgeFinset.card` edges. -/
megatheorem raghavendra_tan_minBisection :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃δ : ℝ⦄, 0 < δ →
      ∃ (r : Polynomial ℕ) (alg : ZeroOneMat × List Bool → List Bool),
        ComputableInPolyTime
          (encodeProdList encodeZeroOneMatrix (id : List Bool → List Bool))
          (id : List Bool → List Bool) alg ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] ⦃ε : ℝ⦄,
          0 ≤ ε →
          (∃ A B : Finset (Fin n), SimpleGraph.IsBisection A B ∧
            ((G.interedges A B).card : ℝ) ≤ ε * (G.edgeFinset.card : ℝ)) →
          let m := r.eval (encodeSimpleGraphFin n G).length
          2 * 2 ^ m ≤ 3 * (Finset.univ.filter fun coins : Fin m → Bool ↦
            let out := alg (simpleGraphToZeroOneMat n G, List.ofFn coins)
            ((G.interedges (decodeBisectionLeft n out)
              (decodeBisectionRight n out)).card : ℝ) ≤
              (C * Real.sqrt ε + δ) * (G.edgeFinset.card : ℝ)).card

/-! ### Section 4: Bundled Interface and `@[megatheorem_corollary]` Consequences -/

/-- Bundled family of randomized polynomial-time Minimum Bisection approximation algorithms
parameterized by the additive slack `δ > 0`. -/
structure RaghavendraTanApproximation where
  /-- Universal constant `C > 0` in the `C * Real.sqrt ε + δ` approximation guarantee. -/
  C : ℝ
  /-- Positivity `0 < C`. -/
  C_pos : 0 < C
  /-- Coin-bound polynomial `r_δ` for each additive error parameter `δ > 0`. -/
  coinPoly : ∀ δ : ℝ, 0 < δ → Polynomial ℕ
  /-- Deterministic polynomial-time rounding machine `alg_δ` for each `δ > 0`. -/
  alg : ∀ δ : ℝ, 0 < δ → ZeroOneMat × List Bool → List Bool
  /-- Polynomial-time computability of `alg δ hδ` for every `δ > 0`. -/
  poly_alg : ∀ ⦃δ : ℝ⦄ (hδ : 0 < δ),
    ComputableInPolyTime
      (encodeProdList encodeZeroOneMatrix (id : List Bool → List Bool))
      (id : List Bool → List Bool) (alg δ hδ)
  /-- Two-thirds success-probability bound on the cut size of the decoded balanced bisection. -/
  prob_bound : ∀ ⦃δ : ℝ⦄ (hδ : 0 < δ) (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    ⦃ε : ℝ⦄, 0 ≤ ε →
      (∃ A B : Finset (Fin n), SimpleGraph.IsBisection A B ∧
        ((G.interedges A B).card : ℝ) ≤ ε * (G.edgeFinset.card : ℝ)) →
      let m := (coinPoly δ hδ).eval (encodeSimpleGraphFin n G).length
      2 * 2 ^ m ≤ 3 * (Finset.univ.filter fun coins : Fin m → Bool ↦
        let out := alg δ hδ (simpleGraphToZeroOneMat n G, List.ofFn coins)
        ((G.interedges (decodeBisectionLeft n out)
          (decodeBisectionRight n out)).card : ℝ) ≤
          (C * Real.sqrt ε + δ) * (G.edgeFinset.card : ℝ)).card

/-- Canonical witness of `RaghavendraTanApproximation` extracted from
`raghavendra_tan_minBisection`. -/
@[megatheorem_corollary]
noncomputable def raghavendraTanApproximation : RaghavendraTanApproximation where
  C := raghavendra_tan_minBisection.choose
  C_pos := raghavendra_tan_minBisection.choose_spec.1
  coinPoly _ hδ := (raghavendra_tan_minBisection.choose_spec.2 hδ).choose
  alg _ hδ := (raghavendra_tan_minBisection.choose_spec.2 hδ).choose_spec.choose
  poly_alg _ hδ := (raghavendra_tan_minBisection.choose_spec.2 hδ).choose_spec.choose_spec.1
  prob_bound _ hδ := (raghavendra_tan_minBisection.choose_spec.2 hδ).choose_spec.choose_spec.2

/-- Edge-fraction and real coin-probability formulation of `raghavendra_tan_minBisection`:
on any graph `G : SimpleGraph (Fin n)` with `0 < G.edgeFinset.card` admitting a balanced bisection
of edge fraction `(G.interedges A B).card / G.edgeFinset.card ≤ ε` (`0 ≤ ε`), every decoded pair
is a valid balanced bisection and the uniform coin probability of achieving edge fraction at most
`C * Real.sqrt ε + δ` is at least `2 / 3`. -/
@[megatheorem_corollary]
theorem raghavendra_tan_minBisection_edge_fraction :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃δ : ℝ⦄, 0 < δ →
      ∃ (r : Polynomial ℕ) (alg : ZeroOneMat × List Bool → List Bool),
        ComputableInPolyTime
          (encodeProdList encodeZeroOneMatrix (id : List Bool → List Bool))
          (id : List Bool → List Bool) alg ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] ⦃ε : ℝ⦄,
          0 < G.edgeFinset.card →
          0 ≤ ε →
          (∃ A B : Finset (Fin n), SimpleGraph.IsBisection A B ∧
            ((G.interedges A B).card : ℝ) / (G.edgeFinset.card : ℝ) ≤ ε) →
          let m := r.eval (encodeSimpleGraphFin n G).length
          (∀ coins : Fin m → Bool,
            let out := alg (simpleGraphToZeroOneMat n G, List.ofFn coins)
            SimpleGraph.IsBisection (decodeBisectionLeft n out)
              (decodeBisectionRight n out)) ∧
          (2 : ℝ) / 3 ≤
            ((Finset.univ.filter fun coins : Fin m → Bool ↦
              let out := alg (simpleGraphToZeroOneMat n G, List.ofFn coins)
              ((G.interedges (decodeBisectionLeft n out)
                (decodeBisectionRight n out)).card : ℝ) / (G.edgeFinset.card : ℝ) ≤
                C * Real.sqrt ε + δ).card : ℝ) / (2 : ℝ) ^ m := by
  obtain ⟨C, hC, hRT⟩ := raghavendra_tan_minBisection
  refine ⟨C, hC, fun {δ} hδ ↦ ?_⟩
  obtain ⟨r, alg, hpoly, halg⟩ := hRT hδ
  refine ⟨r, alg, hpoly, fun n G _ {ε} hedge hε hex ↦ ?_⟩
  refine ⟨fun coins ↦ isBisection_decodeBisection n _, ?_⟩
  dsimp only
  have hedge_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by exact_mod_cast hedge
  obtain ⟨A, B, hAB, hdiv⟩ := hex
  have hex_mul : ∃ A B : Finset (Fin n), SimpleGraph.IsBisection A B ∧
      ((G.interedges A B).card : ℝ) ≤ ε * (G.edgeFinset.card : ℝ) :=
    ⟨A, B, hAB, (div_le_iff₀ hedge_pos).mp hdiv⟩
  have hcount := halg n G hε hex_mul
  dsimp only at hcount
  set m := r.eval (encodeSimpleGraphFin n G).length
  have hfilter_eq :
      (Finset.univ.filter fun coins : Fin m → Bool ↦
        let out := alg (simpleGraphToZeroOneMat n G, List.ofFn coins)
        ((G.interedges (decodeBisectionLeft n out)
          (decodeBisectionRight n out)).card : ℝ) / (G.edgeFinset.card : ℝ) ≤
          C * Real.sqrt ε + δ) =
      (Finset.univ.filter fun coins : Fin m → Bool ↦
        let out := alg (simpleGraphToZeroOneMat n G, List.ofFn coins)
        ((G.interedges (decodeBisectionLeft n out)
          (decodeBisectionRight n out)).card : ℝ) ≤
          (C * Real.sqrt ε + δ) * (G.edgeFinset.card : ℝ)) := by
    ext coins
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact div_le_iff₀ hedge_pos
  rw [hfilter_eq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_div_iff₀ (by norm_num) h2pos]
  have hcast : ((2 * 2 ^ m : ℕ) : ℝ) ≤
      ((3 * (Finset.univ.filter fun coins : Fin m → Bool ↦
        let out := alg (simpleGraphToZeroOneMat n G, List.ofFn coins)
        ((G.interedges (decodeBisectionLeft n out)
          (decodeBisectionRight n out)).card : ℝ) ≤
          (C * Real.sqrt ε + δ) * (G.edgeFinset.card : ℝ)).card : ℕ) : ℝ) := by
    exact_mod_cast hcount
  push_cast at hcast
  linarith

end PaperLib.Computability
