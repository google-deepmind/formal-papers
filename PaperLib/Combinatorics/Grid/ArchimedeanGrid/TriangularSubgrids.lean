module

public import PaperLib.Combinatorics.Grid.ArchimedeanGrid.Defs
public import PaperLib.Combinatorics.Grid.HexagonalLattice
public import PaperLib.Combinatorics.Grid.TriangularLattice
public import PaperLib.Combinatorics.SimpleGraph.IdentifyingCode.Basic

/-!
# Triangular-Lattice Induced Archimedean Grids ($3^6$, $6^3$, $3.6.3.6$, and $3^4.6$)

This module realizes the four triangular-lattice Archimedean grids as faithful Euclidean
unit-distance graphs in `ℂ` and establishes their regularity, counterclockwise cyclic neighbor
orderings, connectedness, vertex-transitivity, dihedral dart-transitivity, twin-freeness, local
neighborhood identities, and `ℤ × ℤ`-periodic models:

1. **Triangular grid ($3^6$, `SimpleGraph.triangularLatticeGraph`)**: unit steps
   `PaperLib.SimpleGraph.triangularStep`, embedding `PaperLib.SimpleGraph.triangularLatticeEmbed`,
   $60^\circ$ rotation, vertex-transitivity, and twin-freeness.
2. **Hexagonal grid ($6^3$, `PaperLib.SimpleGraph.hexagonalGrid`)**: factored onto
   `SimpleGraph.hexagonalLatticeGraph` on `Combinatorics.Grid.hexagonalVertSet` via
   `PaperLib.SimpleGraph.hexagonalVertexEquiv` and
   `PaperLib.SimpleGraph.hexagonalGridIsoHexagonalLatticeGraph`, with unit-distance embedding,
   cyclic neighbors, $3$-regularity, triangle-freeness, connectedness, vertex- and dihedral
   dart-transitivity, twin-freeness, and periodic model.
3. **Trihexagonal grid ($3.6.3.6$, `PaperLib.SimpleGraph.trihexagonalGrid`)**: induced on
   `a % 2 = 0 ∨ b % 2 = 0`, unit-distance embedding, cyclic neighbors, $4$-regularity, opposite
   triangles, connectedness, vertex- and dihedral dart-transitivity, twin-freeness, and periodic
   model.
4. **Snub hexagonal grid ($3^4.6$, `PaperLib.SimpleGraph.snubHexagonalGrid`)**: induced on
   `(2 * a + b) % 7 ≠ 0`, unit-distance embedding, $5$-neighbors, $5$-regularity, properties
   (F1)--(F3), chiral automorphisms, connectedness, twin-freeness, and periodic model.

## Main definitions

* $3^6$: `PaperLib.SimpleGraph.triangularStep`, `PaperLib.SimpleGraph.triangularStepIndex`,
  `PaperLib.SimpleGraph.triangularLatticeEmbed`, `PaperLib.SimpleGraph.triangularLatticeRot60`,
  `PaperLib.SimpleGraph.triangularLatticeRot60Iso`.
* $6^3$: `PaperLib.SimpleGraph.HexagonalVertex`, `PaperLib.SimpleGraph.hexagonalVertexEquiv`,
  `PaperLib.SimpleGraph.hexagonalGrid`,
  `PaperLib.SimpleGraph.hexagonalGridIsoHexagonalLatticeGraph`,
  `PaperLib.SimpleGraph.hexagonalEmbed`, `PaperLib.SimpleGraph.hexagonalCyclicNeighbors`,
  `PaperLib.SimpleGraph.hexagonalShiftIso`, `PaperLib.SimpleGraph.hexagonalPeriodicEquiv`.
* $3.6.3.6$: `PaperLib.SimpleGraph.TrihexagonalVertex`, `PaperLib.SimpleGraph.trihexagonalGrid`,
  `PaperLib.SimpleGraph.trihexagonalEmbed`, `PaperLib.SimpleGraph.trihexagonalMissingStep`,
  `PaperLib.SimpleGraph.trihexagonalOffset`, `PaperLib.SimpleGraph.trihexagonalCyclicNeighbors`,
  `PaperLib.SimpleGraph.trihexagonalShiftIso`, `PaperLib.SimpleGraph.trihexagonalPeriodicEquiv`.
* $3^4.6$: `PaperLib.SimpleGraph.SnubHexagonalVertex`, `PaperLib.SimpleGraph.snubHexagonalGrid`,
  `PaperLib.SimpleGraph.snubHexagonalEmbed`, `PaperLib.SimpleGraph.snubHexagonalCenterIndex`,
  `PaperLib.SimpleGraph.snubHexagonalCenter`, `PaperLib.SimpleGraph.snubHexagonalNeighbor`,
  `PaperLib.SimpleGraph.snubHexagonalNeighborEquiv`, `PaperLib.SimpleGraph.snubHexagonalShiftIso`,
  `PaperLib.SimpleGraph.snubHexagonalRot60Iso`, `PaperLib.SimpleGraph.snubHexagonalPeriodicEquiv`.

## Main results

* $3^6$: `PaperLib.SimpleGraph.isFaithfulUnitDistEmbedding_triangularLatticeGraph`,
  `PaperLib.SimpleGraph.isVertexTransitive_triangularLatticeGraph`,
  `PaperLib.SimpleGraph.isClosedTwinFree_triangularLatticeGraph`,
  `PaperLib.SimpleGraph.isRegularUnitPolygon_triangularStep`.
* $6^3$: `PaperLib.SimpleGraph.isFaithfulUnitDistEmbedding_hexagonalGrid`,
  `PaperLib.SimpleGraph.isRegularOfDegree_hexagonalGrid`,
  `PaperLib.SimpleGraph.cliqueFree_hexagonalGrid`,
  `PaperLib.SimpleGraph.isRegularUnitPolygon_hexagonalCenter`,
  `PaperLib.SimpleGraph.isVertexTransitive_hexagonalGrid`,
  `PaperLib.SimpleGraph.exists_hexagonalAut_map_neighbor`,
  `PaperLib.SimpleGraph.exists_hexagonalAut_truncationAutPerm`,
  `PaperLib.SimpleGraph.connected_hexagonalGrid`,
  `PaperLib.SimpleGraph.isClosedTwinFree_hexagonalGrid`.
* $3.6.3.6$: `PaperLib.SimpleGraph.isFaithfulUnitDistEmbedding_trihexagonalGrid`,
  `PaperLib.SimpleGraph.isRegularOfDegree_trihexagonalGrid`,
  `PaperLib.SimpleGraph.adj_trihexagonalCyclicNeighbors_iff`,
  `PaperLib.SimpleGraph.exists_trihexagonalAut_truncationAutPerm`,
  `PaperLib.SimpleGraph.isVertexTransitive_trihexagonalGrid`,
  `PaperLib.SimpleGraph.connected_trihexagonalGrid`,
  `PaperLib.SimpleGraph.isClosedTwinFree_trihexagonalGrid`.
* $3^4.6$: `PaperLib.SimpleGraph.isFaithfulUnitDistEmbedding_snubHexagonalGrid`,
  `PaperLib.SimpleGraph.isRegularOfDegree_snubHexagonalGrid`,
  `PaperLib.SimpleGraph.adj_snubHexagonalNeighbor_iff`,
  `PaperLib.SimpleGraph.snubHexagonalCenter_neighbors`,
  `PaperLib.SimpleGraph.snubHexagonalNeighbor_return`,
  `PaperLib.SimpleGraph.exists_snubHexagonalAut_preserving_neighbor`,
  `PaperLib.SimpleGraph.isVertexTransitive_snubHexagonalGrid`,
  `PaperLib.SimpleGraph.connected_snubHexagonalGrid`,
  `PaperLib.SimpleGraph.isClosedTwinFree_snubHexagonalGrid`.

## References

* J. H. Conway and N. J. A. Sloane, *Proc. R. Soc. Lond. A* 453 (1997), 2369–2389
  (DOI: 10.1098/rspa.1997.0126).
* M. Baake and U. Grimm, *Z. Kristallogr.* 212 (1997), 253–256 (DOI: 10.1524/zkri.1997.212.4.253).
* R. Shrock and S.-H. Tsai, *Phys. Rev. E* 56 (1997), 4111–4124 (DOI: 10.1103/physreve.56.4111).
* J. Matoušek, *Lectures on Discrete Geometry*, Springer, 2002 (DOI: 10.1007/978-1-4613-0039-7).
* P. McMullen, *Geometric Regular Polytopes*, Cambridge, 2020 (DOI: 10.1017/9781108778992).
* Rudini M. Sampaio, *Identifying codes of Archimedean grids*, arXiv:2610.32192 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace SimpleGraph

open _root_.SimpleGraph _root_.Combinatorics.Grid

section CommonHelpers

private lemma reachable_int_of_step {V : Type*} {G : _root_.SimpleGraph V} (f : ℤ → V)
    (hf : ∀ k : ℤ, G.Reachable (f k) (f (k + 1))) (n : ℤ) : G.Reachable (f 0) (f n) := by
  induction n using Int.induction_on with
  | zero => exact Reachable.refl _
  | succ k ih => exact ih.trans (hf k)
  | pred k ih =>
    have hk := hf (-↑k - 1); rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at hk
    exact ih.trans hk.symm

private lemma comap_adj_of_sub {V : Type*} (f : V → ℤ × ℤ) {u v : V} {d : ℤ × ℤ}
    (h : f u - f v = d) (hd : triangularNorm d = 1) : (triangularLatticeGraph.comap f).Adj u v :=
  by change triangularNorm (f u - f v) = 1; rw [h, hd]

private lemma truncationAutPerm_refl {W : Type*} {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (w : W) (a : Fin d) :
    truncationAutPerm c Iso.refl w a = a :=
  (c w).injective (Subtype.ext (truncationAutPerm_apply c Iso.refl w a))

private lemma truncationAutPerm_trans {W : Type*} {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (φ ψ : H ≃g H) (w : W) (a : Fin d) :
    truncationAutPerm c (φ.trans ψ) w a =
      truncationAutPerm c ψ (φ w) (truncationAutPerm c φ w a) := by
  apply (c (ψ (φ w))).injective; apply Subtype.ext
  have h1 := truncationAutPerm_apply c (φ.trans ψ) w a
  change (c (ψ (φ w)) (truncationAutPerm c (φ.trans ψ) w a)).val = ψ (φ (c w a).val) at h1
  rw [h1, truncationAutPerm_apply, truncationAutPerm_apply]

private lemma truncationAutPerm_symm_eq {W : Type*} {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (φ : H ≃g H) (w : W) (b : Fin d) :
    truncationAutPerm c φ.symm w b = (truncationAutPerm c φ (φ.symm w)).symm b := by
  apply (c (φ.symm w)).injective; apply Subtype.ext
  have h2 := truncationAutPerm_symm_apply c φ (φ.symm w) b
  rw [φ.apply_symm_apply] at h2; exact (truncationAutPerm_apply c φ.symm w b).trans h2.symm

end CommonHelpers

/-! ### 1. Triangular Grid ($3^6$, `SimpleGraph.triangularLatticeGraph`) -/

section TriangularGrid

/-- The six unit step vectors `(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)` of
`SimpleGraph.triangularLatticeGraph` in counterclockwise angular order at multiples of `π / 3`. -/
@[expose] def triangularStep : Fin 6 → ℤ × ℤ
  | 0 => (1, 0) | 1 => (1, 1) | 2 => (0, 1)
  | 3 => (-1, 0) | 4 => (-1, -1) | 5 => (0, -1)
/-- Definitional unfolding of `PaperLib.SimpleGraph.triangularStep`. -/
theorem triangularStep_def (m : Fin 6) : triangularStep m = match m with
  | 0 => (1, 0) | 1 => (1, 1) | 2 => (0, 1)
  | 3 => (-1, 0) | 4 => (-1, -1) | 5 => (0, -1) := rfl

/-- Left inverse of `PaperLib.SimpleGraph.triangularStep`, recovering the direction index in
`Fin 6`. -/
@[expose] def triangularStepIndex (d : ℤ × ℤ) : Fin 6 :=
  if d = (1, 0) then 0 else if d = (1, 1) then 1 else if d = (0, 1) then 2
  else if d = (-1, 0) then 3 else if d = (-1, -1) then 4 else 5
@[simp, grind =]
theorem triangularStepIndex_triangularStep (m : Fin 6) :
    triangularStepIndex (triangularStep m) = m := by fin_cases m <;> decide
/-- The six counterclockwise step vectors are pairwise distinct. -/
theorem triangularStep_injective : Function.Injective triangularStep :=
  Function.LeftInverse.injective triangularStepIndex_triangularStep
@[simp, grind =]
theorem triangularNorm_triangularStep (m : Fin 6) : triangularNorm (triangularStep m) = 1 := by
  fin_cases m <;> decide
@[simp, grind =]
theorem neg_triangularStep (m : Fin 6) : -triangularStep m = triangularStep (m + 3) := by
  fin_cases m <;> rfl
@[simp, grind =]
theorem swap_triangularStep (m : Fin 6) : (triangularStep m).swap = triangularStep (2 - m) := by
  fin_cases m <;> rfl
private lemma triangularNorm_sub_triangularStep_eq_one_iff (a b : Fin 6) :
    triangularNorm (triangularStep a - triangularStep b) = 1 ↔ a - b = 1 ∨ b - a = 1 := by
  fin_cases a <;> fin_cases b <;> decide

/-- Adding any `triangularStep m` produces an adjacent vertex in `triangularLatticeGraph`. -/
theorem triangularLatticeGraph_adj_add_triangularStep (p : ℤ × ℤ) (m : Fin 6) :
    triangularLatticeGraph.Adj p (p + triangularStep m) := by
  rw [triangularLatticeGraph_adj, triangularDist_def, sub_add_cancel_left, triangularNorm_neg,
    triangularNorm_triangularStep]

/-- Adjacency in `SimpleGraph.triangularLatticeGraph` holds iff the difference is some
`triangularStep m`. -/
theorem triangularLatticeGraph_adj_iff_exists_triangularStep {p q : ℤ × ℤ} :
    triangularLatticeGraph.Adj p q ↔ ∃ m : Fin 6, q = p + triangularStep m := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ triangularLatticeGraph_adj_add_triangularStep p m⟩
  have hmem : q ∈ triangularNeighbors p := mem_triangularNeighbors.mpr h
  rw [triangularNeighbors_def] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, Prod.ext (by simp [triangularStep]) (by simp [triangularStep])⟩
  · exact ⟨3, Prod.ext (by simp [triangularStep]; omega) (by simp [triangularStep])⟩
  · exact ⟨2, Prod.ext (by simp [triangularStep]) (by simp [triangularStep])⟩
  · exact ⟨5, Prod.ext (by simp [triangularStep]) (by simp [triangularStep]; omega)⟩
  · exact ⟨1, Prod.ext (by simp [triangularStep]) (by simp [triangularStep])⟩
  · exact ⟨4, Prod.ext (by simp [triangularStep]; omega) (by simp [triangularStep]; omega)⟩

/-- Euclidean placement `(x, y) ↦ (x - y / 2) + (y * √3 / 2) i` embedding `ℤ × ℤ` into `ℂ`. -/
@[expose] noncomputable def triangularLatticeEmbed : (ℤ × ℤ) ↪ ℂ where
  toFun p := ⟨(p.1 : ℝ) - (p.2 : ℝ) / 2, (p.2 : ℝ) * Real.sqrt 3 / 2⟩
  inj' p q h := by
    have him : (p.2 : ℝ) * Real.sqrt 3 / 2 = (q.2 : ℝ) * Real.sqrt 3 / 2 :=
      congrArg _root_.Complex.im h
    have hre : (p.1 : ℝ) - (p.2 : ℝ) / 2 = (q.1 : ℝ) - (q.2 : ℝ) / 2 :=
      congrArg _root_.Complex.re h
    have hsqrt : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hy_r : (p.2 : ℝ) = (q.2 : ℝ) := mul_right_cancel₀ hsqrt (by linarith)
    exact Prod.ext (Int.cast_injective (by linarith : (p.1 : ℝ) = (q.1 : ℝ)))
      (Int.cast_injective hy_r)
/-- Definitional unfolding of `PaperLib.SimpleGraph.triangularLatticeEmbed`. -/
theorem triangularLatticeEmbed_def (p : ℤ × ℤ) :
    triangularLatticeEmbed p = ⟨(p.1 : ℝ) - (p.2 : ℝ) / 2, (p.2 : ℝ) * Real.sqrt 3 / 2⟩ := rfl
@[simp, grind =]
theorem triangularLatticeEmbed_re (p : ℤ × ℤ) :
    (triangularLatticeEmbed p).re = (p.1 : ℝ) - (p.2 : ℝ) / 2 := rfl
@[simp, grind =]
theorem triangularLatticeEmbed_im (p : ℤ × ℤ) :
    (triangularLatticeEmbed p).im = (p.2 : ℝ) * Real.sqrt 3 / 2 := rfl
/-- Additivity of `PaperLib.SimpleGraph.triangularLatticeEmbed`. -/
theorem triangularLatticeEmbed_add (p q : ℤ × ℤ) :
    triangularLatticeEmbed (p + q) = triangularLatticeEmbed p + triangularLatticeEmbed q :=
  _root_.Complex.ext (by simp; ring) (by simp; ring)
/-- Subtraction preservation of `PaperLib.SimpleGraph.triangularLatticeEmbed`. -/
theorem triangularLatticeEmbed_sub (p q : ℤ × ℤ) :
    triangularLatticeEmbed (p - q) = triangularLatticeEmbed p - triangularLatticeEmbed q :=
  _root_.Complex.ext (by simp; ring) (by simp; ring)

/-- Squared Euclidean modulus:
`Complex.normSq (triangularLatticeEmbed (x, y)) = x^2 - x * y + y^2`. -/
theorem normSq_triangularLatticeEmbed (p : ℤ × ℤ) :
    _root_.Complex.normSq (triangularLatticeEmbed p) =
      ((p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 : ℤ) : ℝ) := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [_root_.Complex.normSq_apply, triangularLatticeEmbed_re, triangularLatticeEmbed_im]
  calc ((p.1 : ℝ) - (p.2 : ℝ) / 2) * ((p.1 : ℝ) - (p.2 : ℝ) / 2) +
        (p.2 : ℝ) * Real.sqrt 3 / 2 * ((p.2 : ℝ) * Real.sqrt 3 / 2)
      = (p.1 : ℝ) ^ 2 - (p.1 : ℝ) * (p.2 : ℝ) +
          (p.2 : ℝ) ^ 2 * (1 + Real.sqrt 3 * Real.sqrt 3) / 4 := by ring
    _ = ((p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 : ℤ) : ℝ) := by rw [hsq]; push_cast; ring

private lemma sq_sub_mul_add_sq_eq_one_iff (a b : ℤ) :
    a ^ 2 - a * b + b ^ 2 = 1 ↔ triangularNorm (a, b) = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 : a ^ 2 + b ^ 2 + (a - b) ^ 2 = 2 := by linarith
    have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a - b)]
    have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg (a - b)]
    have hab : -1 ≤ a - b ∧ a - b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
    have hne : ¬ (a = 0 ∧ b = 0) := by rintro ⟨rfl, rfl⟩; norm_num at h
    rw [triangularNorm_mk]; omega
  · rw [triangularNorm_mk] at h
    have hc : (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨
        (a = 0 ∧ b = -1) ∨ (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num

/-- `PaperLib.SimpleGraph.triangularLatticeEmbed` is a faithful Euclidean unit-distance embedding
of `SimpleGraph.triangularLatticeGraph` into `ℂ`. -/
theorem isFaithfulUnitDistEmbedding_triangularLatticeGraph :
    IsFaithfulUnitDistEmbedding triangularLatticeGraph triangularLatticeEmbed := by
  rw [isFaithfulUnitDistEmbedding_iff_normSq]; intro u v _
  rw [← triangularLatticeEmbed_sub, normSq_triangularLatticeEmbed]
  norm_cast; exact (sq_sub_mul_add_sq_eq_one_iff (u - v).1 (u - v).2).symm

/-- Counterclockwise $60^\circ$ lattice rotation `(x, y) ↦ (x - y, x)` on `ℤ × ℤ`. -/
@[expose] def triangularLatticeRot60 (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - p.2, p.1)
/-- Definitional unfolding of `PaperLib.SimpleGraph.triangularLatticeRot60`. -/
theorem triangularLatticeRot60_def (p : ℤ × ℤ) : triangularLatticeRot60 p = (p.1 - p.2, p.1) := rfl
/-- Additivity of `PaperLib.SimpleGraph.triangularLatticeRot60`. -/
theorem triangularLatticeRot60_add (p q : ℤ × ℤ) :
    triangularLatticeRot60 (p + q) = triangularLatticeRot60 p + triangularLatticeRot60 q :=
  Prod.ext (by simp [triangularLatticeRot60_def]; omega) (by simp [triangularLatticeRot60_def])
/-- Subtraction preservation of `PaperLib.SimpleGraph.triangularLatticeRot60`. -/
theorem triangularLatticeRot60_sub (p q : ℤ × ℤ) :
    triangularLatticeRot60 (p - q) = triangularLatticeRot60 p - triangularLatticeRot60 q :=
  Prod.ext (by simp [triangularLatticeRot60_def]; omega) (by simp [triangularLatticeRot60_def])
@[simp, grind =]
theorem triangularLatticeRot60_triangularStep (m : Fin 6) :
    triangularLatticeRot60 (triangularStep m) = triangularStep (m + 1) := by fin_cases m <;> rfl
@[simp, grind =]
theorem triangularNorm_triangularLatticeRot60 (p : ℤ × ℤ) :
    triangularNorm (triangularLatticeRot60 p) = triangularNorm p := by
  rcases p with ⟨x, y⟩; simp only [triangularLatticeRot60_def, triangularNorm_mk]; omega

/-- Counterclockwise $60^\circ$ rotation `PaperLib.SimpleGraph.triangularLatticeRot60` as a graph
automorphism of `SimpleGraph.triangularLatticeGraph`. -/
@[expose] def triangularLatticeRot60Iso : triangularLatticeGraph ≃g triangularLatticeGraph where
  toFun := triangularLatticeRot60
  invFun p := (p.2, p.2 - p.1)
  left_inv p := by ext <;> simp [triangularLatticeRot60_def]
  right_inv p := by ext <;> simp [triangularLatticeRot60_def]
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, triangularLatticeGraph_adj, triangularDist_def,
      ← triangularLatticeRot60_sub, triangularNorm_triangularLatticeRot60]
@[simp, grind =]
theorem triangularLatticeRot60Iso_apply (p : ℤ × ℤ) :
    triangularLatticeRot60Iso p = triangularLatticeRot60 p := rfl
@[simp, grind =]
theorem triangularLatticeRot60Iso_symm_apply (p : ℤ × ℤ) :
    triangularLatticeRot60Iso.symm p = (p.2, p.2 - p.1) := rfl

/-- The planar triangular lattice graph `SimpleGraph.triangularLatticeGraph` is
vertex-transitive. -/
theorem isVertexTransitive_triangularLatticeGraph : triangularLatticeGraph.IsVertexTransitive := by
  rw [isVertexTransitive_iff]; exact fun u v ↦ ⟨triangularTranslateIso (v - u), by simp⟩

/-- The planar triangular lattice graph `SimpleGraph.triangularLatticeGraph` is twin-free. -/
theorem isClosedTwinFree_triangularLatticeGraph : triangularLatticeGraph.IsClosedTwinFree := by
  refine isClosedTwinFree_of_exists_adj_not_adj fun u v huv ↦ ?_
  obtain ⟨m, rfl⟩ := triangularLatticeGraph_adj_iff_exists_triangularStep.mp huv
  refine ⟨u + triangularStep (m + 3), triangularLatticeGraph_adj_add_triangularStep u (m + 3),
    fun heq ↦ ?_, ?_⟩
  · have hm : m + 3 = m := triangularStep_injective (add_left_cancel heq)
    fin_cases m <;> simp at hm
  · rw [triangularLatticeGraph_adj, triangularDist_def, add_sub_add_left_eq_sub]
    fin_cases m <;> decide

private lemma triangularLatticeEmbed_triangularStep_eq_regularUnitPolygon (i : Fin 6) :
    triangularLatticeEmbed (triangularStep i) = Complex.regularUnitPolygon 6 i := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  let ω : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
  have hω2 : ω ^ 2 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := _root_.Complex.ext
    (by simp [ω, sq, _root_.Complex.mul_re]; nlinarith)
    (by simp [ω, sq, _root_.Complex.mul_im]; ring)
  have hω3 : ω ^ 3 = -1 := by
    rw [show ω ^ 3 = ω ^ 2 * ω ^ 1 from pow_add ω 2 1, pow_one, hω2]
    exact _root_.Complex.ext
      (by simp [ω, _root_.Complex.mul_re]; nlinarith) (by simp [ω, _root_.Complex.mul_im]; ring)
  rw [Complex.regularUnitPolygon_def]; simp only [Nat.cast_ofNat, Real.sin_pi_div_six]
  have hinv : (((2 * (1 / 2 : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by norm_num
  have hexp1 : _root_.Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * _root_.Complex.I) = ω := by
    rw [_root_.Complex.exp_ofReal_mul_I, Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply _root_.Complex.ext <;> simp [ω]
  have hexp_pow : ∀ k : ℕ,
      _root_.Complex.exp ((((2 * Real.pi / 6 * (k : ℝ)) : ℝ) : ℂ) * _root_.Complex.I) =
        ω ^ k := fun k ↦ by
    have harg : (((2 * Real.pi / 6 * (k : ℝ)) : ℝ) : ℂ) * _root_.Complex.I =
        (k : ℕ) * (((Real.pi / 3 : ℝ) : ℂ) * _root_.Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_natCast_mul, hexp1]
  rw [hinv, one_mul, hexp_pow i.val]
  fin_cases i <;> dsimp
  · apply _root_.Complex.ext <;> simp [triangularStep]
  · exact _root_.Complex.ext (by simp [triangularStep, ω]; norm_num) (by simp [triangularStep, ω])
  · rw [hω2]; exact _root_.Complex.ext
      (by simp [triangularStep]; norm_num) (by simp [triangularStep])
  · rw [hω3]; apply _root_.Complex.ext <;> simp [triangularStep]
  · rw [show ω ^ 4 = ω ^ 3 * ω ^ 1 from pow_add ω 3 1, hω3, pow_one]
    exact _root_.Complex.ext
      (by simp [triangularStep, ω]; norm_num) (by simp [triangularStep, ω]; ring)
  · rw [show ω ^ 5 = ω ^ 3 * ω ^ 2 from pow_add ω 3 2, hω3, hω2]
    exact _root_.Complex.ext (by simp [triangularStep]) (by simp [triangularStep]; ring)

/-- For every center `h : ℤ × ℤ`, `i ↦ triangularLatticeEmbed (h + triangularStep i)` forms a
regular unit-side hexagon in `ℂ`. -/
theorem isRegularUnitPolygon_triangularStep (h : ℤ × ℤ) :
    Complex.IsRegularUnitPolygon 6
      (fun i : Fin 6 ↦ triangularLatticeEmbed (h + triangularStep i)) := by
  have heq : (fun i : Fin 6 ↦ triangularLatticeEmbed (h + triangularStep i)) =
      fun i : Fin 6 ↦ triangularLatticeEmbed h + Complex.regularUnitPolygon 6 i := by
    ext i; rw [triangularLatticeEmbed_add]
    rw [triangularLatticeEmbed_triangularStep_eq_regularUnitPolygon]
  rw [heq]; exact (Complex.isRegularUnitPolygon_regularUnitPolygon (by decide)).add_left _

end TriangularGrid

/-! ### 2. Hexagonal Grid ($6^3$, `PaperLib.SimpleGraph.hexagonalGrid`) -/

section HexagonalGrid

/-- Vertex type of the hexagonal grid $6^3$, consisting of lattice points
`(a, b) : ℤ × ℤ` with `(a + b) % 3 ≠ 0`. -/
@[ext] structure HexagonalVertex : Type where
  /-- Underlying triangular-lattice coordinates. -/
  coords : ℤ × ℤ
  /-- Modular exclusion condition `(coords.1 + coords.2) % 3 ≠ 0`. -/
  mod_ne : (coords.1 + coords.2) % 3 ≠ 0
  deriving DecidableEq
/-- `(1, 0)` witnesses nonemptiness of `PaperLib.SimpleGraph.HexagonalVertex`. -/
instance instNonemptyHexagonalVertex : Nonempty HexagonalVertex := ⟨⟨(1, 0), by decide⟩⟩
/-- Canonical equivalence between `PaperLib.SimpleGraph.HexagonalVertex` and
`Combinatorics.Grid.hexagonalVertSet`. -/
@[expose] def hexagonalVertexEquiv : HexagonalVertex ≃ hexagonalVertSet where
  toFun v := ⟨v.coords, v.mod_ne⟩
  invFun v := ⟨v.val, v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Forward coordinate evaluation of `PaperLib.SimpleGraph.hexagonalVertexEquiv`. -/
@[simp, grind =]
theorem hexagonalVertexEquiv_apply_coe (v : HexagonalVertex) :
    (hexagonalVertexEquiv v).val = v.coords := rfl
/-- Inverse coordinate evaluation of `PaperLib.SimpleGraph.hexagonalVertexEquiv`. -/
@[simp, grind =]
theorem hexagonalVertexEquiv_symm_apply_coords (v : hexagonalVertSet) :
    (hexagonalVertexEquiv.symm v).coords = v.val := rfl
/-- The hexagonal (honeycomb) Archimedean grid $6^3$, factored onto
`SimpleGraph.hexagonalLatticeGraph` via `PaperLib.SimpleGraph.hexagonalVertexEquiv`. -/
@[expose] def hexagonalGrid : _root_.SimpleGraph HexagonalVertex :=
  hexagonalLatticeGraph.comap hexagonalVertexEquiv
/-- Definitional unfolding of `PaperLib.SimpleGraph.hexagonalGrid`. -/
theorem hexagonalGrid_def :
    hexagonalGrid = triangularLatticeGraph.comap HexagonalVertex.coords := rfl
@[simp, grind =]
theorem hexagonalGrid_adj {u v : HexagonalVertex} :
    hexagonalGrid.Adj u v ↔ triangularLatticeGraph.Adj u.coords v.coords := Iff.rfl
/-- Decidable adjacency relation on `PaperLib.SimpleGraph.hexagonalGrid`. -/
instance instDecidableRelHexagonalGridAdj : DecidableRel hexagonalGrid.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (triangularLatticeGraph.Adj u.coords v.coords))
/-- Canonical graph isomorphism between `PaperLib.SimpleGraph.hexagonalGrid` and
`SimpleGraph.hexagonalLatticeGraph`. -/
@[expose] def hexagonalGridIsoHexagonalLatticeGraph :
    hexagonalGrid ≃g hexagonalLatticeGraph where
  toEquiv := hexagonalVertexEquiv
  map_rel_iff' := Iff.rfl
/-- Forward evaluation of `PaperLib.SimpleGraph.hexagonalGridIsoHexagonalLatticeGraph`. -/
@[simp, grind =]
theorem hexagonalGridIsoHexagonalLatticeGraph_apply (v : HexagonalVertex) :
    hexagonalGridIsoHexagonalLatticeGraph v = hexagonalVertexEquiv v := rfl
/-- Inverse evaluation of `PaperLib.SimpleGraph.hexagonalGridIsoHexagonalLatticeGraph`. -/
@[simp, grind =]
theorem hexagonalGridIsoHexagonalLatticeGraph_symm_apply (v : hexagonalVertSet) :
    hexagonalGridIsoHexagonalLatticeGraph.symm v = hexagonalVertexEquiv.symm v := rfl

/-- Euclidean placement of `PaperLib.SimpleGraph.HexagonalVertex` in `ℂ`. -/
@[expose] noncomputable def hexagonalEmbed : HexagonalVertex ↪ ℂ :=
  ⟨fun v ↦ triangularLatticeEmbed v.coords,
    fun _ _ h ↦ HexagonalVertex.ext (triangularLatticeEmbed.injective h)⟩
/-- Definitional unfolding of `PaperLib.SimpleGraph.hexagonalEmbed`. -/
theorem hexagonalEmbed_def :
    hexagonalEmbed = ⟨fun v ↦ triangularLatticeEmbed v.coords,
      fun _ _ h ↦ HexagonalVertex.ext (triangularLatticeEmbed.injective h)⟩ := rfl
@[simp, grind =]
theorem hexagonalEmbed_apply (v : HexagonalVertex) :
    hexagonalEmbed v = triangularLatticeEmbed v.coords := rfl
/-- `PaperLib.SimpleGraph.hexagonalEmbed` is a faithful Euclidean unit-distance embedding of
`PaperLib.SimpleGraph.hexagonalGrid` into `ℂ`. -/
theorem isFaithfulUnitDistEmbedding_hexagonalGrid :
    IsFaithfulUnitDistEmbedding hexagonalGrid hexagonalEmbed :=
  IsFaithfulUnitDistEmbedding.comap isFaithfulUnitDistEmbedding_triangularLatticeGraph
    ⟨HexagonalVertex.coords, fun _ _ h ↦ HexagonalVertex.ext h⟩

private lemma hexagonal_step_exists {w : HexagonalVertex} {m : Fin 6}
    (hm : ((w.coords + triangularStep m).1 + (w.coords + triangularStep m).2) % 3 ≠ 0) :
    ∃ k : Fin 3, m = if (w.coords.1 + w.coords.2) % 3 = 1 then
      ⟨2 * k.val, by omega⟩ else ⟨2 * k.val + 1, by omega⟩ := by
  rcases emod_three_eq_one_or_two_of_mem_hexagonalVertSet w.mod_ne with h | h <;> fin_cases m <;>
    simp only [triangularStep, Prod.fst_add, Prod.snd_add] at hm <;>
    first | omega | (simp only [h, ↓reduceIte, show ¬(2 : ℤ) = 1 by decide]; decide)

/-- Counterclockwise cyclic neighbor equivalence `Fin 3 ≃ hexagonalGrid.neighborSet w` at each
vertex `w : HexagonalVertex`. -/
@[expose] def hexagonalCyclicNeighbors (w : HexagonalVertex) :
    Fin 3 ≃ hexagonalGrid.neighborSet w where
  toFun k :=
    ⟨⟨w.coords + triangularStep (if (w.coords.1 + w.coords.2) % 3 = 1 then
        ⟨2 * k.val, by omega⟩ else ⟨2 * k.val + 1, by omega⟩), by
      have _hw := w.mod_ne
      by_cases h1 : (w.coords.1 + w.coords.2) % 3 = 1 <;>
        fin_cases k <;> simp [h1, triangularStep] <;> omega⟩,
      triangularLatticeGraph_adj_add_triangularStep w.coords _⟩
  invFun u := ⟨(triangularStepIndex (u.val.coords - w.coords)).val / 2, by omega⟩
  left_inv k := by by_cases h1 : (w.coords.1 + w.coords.2) % 3 = 1 <;> fin_cases k <;> simp [h1]
  right_inv u := by
    rcases u with ⟨u_val, hu_adj⟩
    obtain ⟨m, hm⟩ :=
      triangularLatticeGraph_adj_iff_exists_triangularStep.mp (hexagonalGrid_adj.mp hu_adj)
    obtain ⟨k, rfl⟩ := hexagonal_step_exists (hm ▸ u_val.mod_ne)
    apply Subtype.ext; apply HexagonalVertex.ext; dsimp only
    have hsub : u_val.coords - w.coords = triangularStep
        (if (w.coords.1 + w.coords.2) % 3 = 1 then ⟨2 * k.val, by omega⟩
          else ⟨2 * k.val + 1, by omega⟩) := by rw [hm, add_sub_cancel_left]
    simp only [hsub, triangularStepIndex_triangularStep]
    by_cases h1 : (w.coords.1 + w.coords.2) % 3 = 1 <;> fin_cases k <;> simp [h1, hm]
@[simp, grind =]
theorem hexagonalCyclicNeighbors_apply_coe (w : HexagonalVertex) (k : Fin 3) :
    (hexagonalCyclicNeighbors w k).val.coords = w.coords + triangularStep
      (if (w.coords.1 + w.coords.2) % 3 = 1 then ⟨2 * k.val, by omega⟩
        else ⟨2 * k.val + 1, by omega⟩) := rfl
/-- Local finiteness of `PaperLib.SimpleGraph.hexagonalGrid`, witnessed by
`hexagonalCyclicNeighbors`. -/
instance instLocallyFiniteHexagonalGrid : hexagonalGrid.LocallyFinite :=
  fun w ↦ Fintype.ofEquiv (Fin 3) (hexagonalCyclicNeighbors w)
/-- Every vertex of `PaperLib.SimpleGraph.hexagonalGrid` has degree `3`. -/
@[simp]
theorem hexagonalGrid_degree (w : HexagonalVertex) : hexagonalGrid.degree w = 3 :=
  (hexagonalGridIsoHexagonalLatticeGraph.degree_eq w).symm.trans (hexagonalLatticeGraph_degree _)
/-- The hexagonal grid `PaperLib.SimpleGraph.hexagonalGrid` is cubic ($3$-regular). -/
theorem isRegularOfDegree_hexagonalGrid : hexagonalGrid.IsRegularOfDegree 3 := hexagonalGrid_degree

/-- Every edge of `PaperLib.SimpleGraph.hexagonalGrid` joins opposite residue classes modulo `3`. -/
theorem hexagonalGrid_mod_ne_of_adj {u v : HexagonalVertex} (h : hexagonalGrid.Adj u v) :
    (u.coords.1 + u.coords.2) % 3 ≠ (v.coords.1 + v.coords.2) % 3 := by
  rcases isBipartiteWith_hexagonalLatticeGraph.mem_of_adj
      (hexagonalGridIsoHexagonalLatticeGraph.map_rel_iff.mpr h) with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
    simp_all

/-- The hexagonal grid `PaperLib.SimpleGraph.hexagonalGrid` is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_hexagonalGrid : hexagonalGrid.CliqueFree 3 := by
  intro t ht
  refine cliqueFree_three_hexagonalLatticeGraph
    (t.map hexagonalGridIsoHexagonalLatticeGraph.toEquiv.toEmbedding) ⟨?_, by simp [ht.card_eq]⟩
  intro u hu v hv huv
  rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
  rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
  exact hexagonalGridIsoHexagonalLatticeGraph.map_rel_iff.mpr
    (ht.isClique hu' hv' (fun h ↦ huv (congrArg _ h)))

/-- Around every deleted center `h : ℤ × ℤ` with `(h.1 + h.2) % 3 = 0`, all six unit-step neighbors
belong to `PaperLib.SimpleGraph.HexagonalVertex` and embed to a regular unit-side hexagon in
`ℂ`. -/
theorem isRegularUnitPolygon_hexagonalCenter {h : ℤ × ℤ} (hh : (h.1 + h.2) % 3 = 0) :
    (∀ i : Fin 6, ((h + triangularStep i).1 + (h + triangularStep i).2) % 3 ≠ 0) ∧
      Complex.IsRegularUnitPolygon 6
        (fun i : Fin 6 ↦ hexagonalEmbed
          ⟨h + triangularStep i, by fin_cases i <;> simp [triangularStep] <;> omega⟩) :=
  ⟨fun i ↦ by fin_cases i <;> simp [triangularStep] <;> omega,
    by simpa using isRegularUnitPolygon_triangularStep h⟩

/-- Sublattice shift `p ↦ p + (d.1, 3 * d.2 - d.1)` as an automorphism of `hexagonalGrid`. -/
@[expose] def hexagonalShiftIso (d : ℤ × ℤ) : hexagonalGrid ≃g hexagonalGrid :=
  (hexagonalGridIsoHexagonalLatticeGraph.trans
    (_root_.SimpleGraph.hexagonalTranslateIso (d.1, 3 * d.2 - d.1) (by omega))).trans
    hexagonalGridIsoHexagonalLatticeGraph.symm
@[simp, grind =]
theorem hexagonalShiftIso_apply_coe (d : ℤ × ℤ) (v : HexagonalVertex) :
    (hexagonalShiftIso d v).coords = v.coords + (d.1, 3 * d.2 - d.1) := rfl

private def hexagonalRot120AtIso (c : HexagonalVertex) : hexagonalGrid ≃g hexagonalGrid where
  toFun v := ⟨triangularLatticeRot60 (triangularLatticeRot60 (v.coords - c.coords)) + c.coords, by
    have := v.mod_ne; dsimp only [triangularLatticeRot60_def, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub]; omega⟩
  invFun v := ⟨(v.coords.2 - c.coords.2 - (v.coords.1 - c.coords.1),
      -(v.coords.1 - c.coords.1)) + c.coords,
    by have := v.mod_ne; dsimp only [Prod.fst_add, Prod.snd_add]; omega⟩
  left_inv v := HexagonalVertex.ext (by ext <;> (dsimp [triangularLatticeRot60_def]; ring))
  right_inv v := HexagonalVertex.ext (by ext <;> (dsimp [triangularLatticeRot60_def]; ring))
  map_rel_iff' {u v} := by
    change triangularDist (triangularLatticeRot60 (triangularLatticeRot60 (u.coords - c.coords)) +
        c.coords) (triangularLatticeRot60 (triangularLatticeRot60 (v.coords - c.coords)) +
        c.coords) = 1 ↔ triangularDist u.coords v.coords = 1
    rw [triangularDist_add_right, triangularDist_def, triangularDist_def,
      ← triangularLatticeRot60_sub, ← triangularLatticeRot60_sub,
      triangularNorm_triangularLatticeRot60, triangularNorm_triangularLatticeRot60,
      sub_sub_sub_cancel_right]

private lemma hexagonalRot120AtIso_cyclicNeighbor (c : HexagonalVertex) (k : Fin 3) :
    hexagonalRot120AtIso c (hexagonalCyclicNeighbors c k).val =
      (hexagonalCyclicNeighbors c (k + 1)).val := by
  apply HexagonalVertex.ext
  change triangularLatticeRot60 (triangularLatticeRot60
      ((hexagonalCyclicNeighbors c k).val.coords - c.coords)) + c.coords =
    (hexagonalCyclicNeighbors c (k + 1)).val.coords
  rw [hexagonalCyclicNeighbors_apply_coe, hexagonalCyclicNeighbors_apply_coe, add_sub_cancel_left]
  by_cases h1 : (c.coords.1 + c.coords.2) % 3 = 1 <;> fin_cases k
  all_goals
    simp only [h1, ↓reduceIte, triangularLatticeRot60_triangularStep]
    exact (congrArg (· + c.coords) rfl).trans (add_comm _ _)

/-- Periodic model equivalence `((ℤ × ℤ) × Fin 2) ≃ HexagonalVertex` sending `((a, b), k)` to
`⟨(a, 3 * b + (if k.1 = 0 then 1 else 2) - a), _⟩`. -/
@[expose] def hexagonalPeriodicEquiv : ((ℤ × ℤ) × Fin 2) ≃ HexagonalVertex where
  toFun x := ⟨(x.1.1, 3 * x.1.2 + (if x.2.val = 0 then 1 else 2) - x.1.1), by
    rcases x with ⟨⟨a, b⟩, k⟩; fin_cases k <;> dsimp <;> omega⟩
  invFun v := ((v.coords.1, (v.coords.1 + v.coords.2) / 3),
    if (v.coords.1 + v.coords.2) % 3 = 1 then 0 else 1)
  left_inv x := by
    rcases x with ⟨⟨a, b⟩, k⟩
    fin_cases k <;> exact Prod.ext (Prod.ext rfl (by dsimp; omega))
      (Fin.ext (by dsimp; split_ifs <;> first | rfl | omega))
  right_inv v := by
    have hv := v.mod_ne; apply HexagonalVertex.ext
    by_cases h1 : (v.coords.1 + v.coords.2) % 3 = 1 <;> exact Prod.ext rfl (by simp [h1]; omega)
@[simp, grind =]
theorem hexagonalPeriodicEquiv_apply_coe (x : (ℤ × ℤ) × Fin 2) :
    (hexagonalPeriodicEquiv x).coords =
      (x.1.1, 3 * x.1.2 + (if x.2.val = 0 then 1 else 2) - x.1.1) := rfl
/-- Shifting `(a, b)` by `d` in `hexagonalPeriodicEquiv` corresponds to `hexagonalShiftIso d`. -/
@[simp]
theorem hexagonalPeriodicEquiv_add (p d : ℤ × ℤ) (k : Fin 2) :
    hexagonalPeriodicEquiv (p + d, k) = hexagonalShiftIso d (hexagonalPeriodicEquiv (p, k)) :=
  HexagonalVertex.ext (Prod.ext rfl (by simp; ring))

/-- The hexagonal grid `PaperLib.SimpleGraph.hexagonalGrid` is vertex-transitive. -/
theorem isVertexTransitive_hexagonalGrid : hexagonalGrid.IsVertexTransitive := by
  rw [isVertexTransitive_iff]; intro u v
  have hu := u.mod_ne; have hv := v.mod_ne
  by_cases hmod : (u.coords.1 + u.coords.2) % 3 = (v.coords.1 + v.coords.2) % 3
  · exact ⟨hexagonalShiftIso (v.coords.1 - u.coords.1,
      (v.coords.1 + v.coords.2 - (u.coords.1 + u.coords.2)) / 3),
      HexagonalVertex.ext (Prod.ext (by simp) (by simp; omega))⟩
  · exact ⟨((hexagonalGridIsoHexagonalLatticeGraph.trans _root_.SimpleGraph.hexagonalNegIso).trans
      hexagonalGridIsoHexagonalLatticeGraph.symm).trans
      (hexagonalShiftIso (v.coords.1 + u.coords.1,
        (v.coords.1 + v.coords.2 + u.coords.1 + u.coords.2) / 3)),
      HexagonalVertex.ext (Prod.ext (by simp) (by simp; omega))⟩

private lemma exists_hexagonalRot_cyclicNeighbor (c : HexagonalVertex) (k₁ k₂ : Fin 3) :
    ∃ α : hexagonalGrid ≃g hexagonalGrid,
      α c = c ∧ α (hexagonalCyclicNeighbors c k₁).val = (hexagonalCyclicNeighbors c k₂).val := by
  let rot := hexagonalRot120AtIso c
  have h0 : rot c = c :=
    HexagonalVertex.ext (by ext <;> simp [rot, hexagonalRot120AtIso, triangularLatticeRot60_def])
  have h1 := hexagonalRot120AtIso_cyclicNeighbor c
  have h2 : ∀ j : Fin 3, (rot.trans rot) c = c ∧
      (rot.trans rot) (hexagonalCyclicNeighbors c j).val =
        (hexagonalCyclicNeighbors c (j + 1 + 1)).val := fun j ↦
    ⟨by change rot (rot c) = c; rw [h0, h0], by change rot (rot _) = _; rw [h1, h1]⟩
  fin_cases k₁ <;> fin_cases k₂ <;> dsimp <;>
    first | exact ⟨Iso.refl, rfl, rfl⟩ | exact ⟨rot, h0, h1 _⟩ | exact ⟨rot.trans rot, h2 _⟩

/-- Dart-transitivity of `PaperLib.SimpleGraph.hexagonalGrid`. -/
theorem exists_hexagonalAut_map_neighbor (w₁ w₂ : HexagonalVertex)
    (u₁ : hexagonalGrid.neighborSet w₁) (u₂ : hexagonalGrid.neighborSet w₂) :
    ∃ φ : hexagonalGrid ≃g hexagonalGrid, φ w₁ = w₂ ∧ φ u₁.val = u₂.val := by
  obtain ⟨ψ, hψ⟩ := isVertexTransitive_iff.mp isVertexTransitive_hexagonalGrid w₁ w₂
  have hmem : ψ u₁.val ∈ hexagonalGrid.neighborSet w₂ := by
    rw [mem_neighborSet, ← hψ]; exact ψ.map_adj_iff.mpr u₁.property
  let k₁ : Fin 3 := (hexagonalCyclicNeighbors w₂).symm ⟨ψ u₁.val, hmem⟩
  let k₂ : Fin 3 := (hexagonalCyclicNeighbors w₂).symm u₂
  have hk₁ : (hexagonalCyclicNeighbors w₂ k₁).val = ψ u₁.val :=
    congrArg Subtype.val ((hexagonalCyclicNeighbors w₂).apply_symm_apply ⟨ψ u₁.val, hmem⟩)
  have hk₂ : (hexagonalCyclicNeighbors w₂ k₂).val = u₂.val :=
    congrArg Subtype.val ((hexagonalCyclicNeighbors w₂).apply_symm_apply u₂)
  obtain ⟨α, hα_c, hα_k⟩ := exists_hexagonalRot_cyclicNeighbor w₂ k₁ k₂
  refine ⟨ψ.trans α, by change α (ψ w₁) = w₂; rw [hψ, hα_c], ?_⟩
  change α (ψ u₁.val) = u₂.val; rw [← hk₁, hα_k, hk₂]

/-- Dihedral dart-transitivity of `PaperLib.SimpleGraph.hexagonalGrid` wrt
`hexagonalCyclicNeighbors`. -/
theorem exists_hexagonalAut_truncationAutPerm (x y : HexagonalVertex × Fin 3) :
    ∃ φ : hexagonalGrid ≃g hexagonalGrid,
      (∀ w : HexagonalVertex, ∀ a b : Fin 3,
        (cycleGraph 3).Adj (truncationAutPerm hexagonalCyclicNeighbors φ w a)
          (truncationAutPerm hexagonalCyclicNeighbors φ w b) ↔ (cycleGraph 3).Adj a b) ∧
      φ x.1 = y.1 ∧ truncationAutPerm hexagonalCyclicNeighbors φ x.1 x.2 = y.2 := by
  obtain ⟨φ, h1, h2⟩ := exists_hexagonalAut_map_neighbor x.1 y.1
    (hexagonalCyclicNeighbors x.1 x.2) (hexagonalCyclicNeighbors y.1 y.2)
  refine ⟨φ, fun w a b ↦ by simp [cycleGraph_three_eq_top,
    (truncationAutPerm hexagonalCyclicNeighbors φ w).injective.eq_iff], h1, ?_⟩
  apply (hexagonalCyclicNeighbors y.1).injective; apply Subtype.ext
  have hp := truncationAutPerm_apply hexagonalCyclicNeighbors φ x.1 x.2; rwa [h1, h2] at hp

/-- The hexagonal grid `PaperLib.SimpleGraph.hexagonalGrid` is connected. -/
theorem connected_hexagonalGrid : hexagonalGrid.Connected :=
  hexagonalGridIsoHexagonalLatticeGraph.symm.connected_iff.mp connected_hexagonalLatticeGraph

/-- The hexagonal grid `PaperLib.SimpleGraph.hexagonalGrid` is twin-free. -/
theorem isClosedTwinFree_hexagonalGrid : hexagonalGrid.IsClosedTwinFree := by
  refine isClosedTwinFree_of_exists_adj_not_adj fun u v huv ↦ ?_
  let k : Fin 3 := (hexagonalCyclicNeighbors u).symm ⟨v, huv⟩
  let w : HexagonalVertex := (hexagonalCyclicNeighbors u (k + 1)).val
  have huw : hexagonalGrid.Adj u w := (hexagonalCyclicNeighbors u (k + 1)).property
  refine ⟨w, huw, fun heq ↦ ?_, fun hvw ↦ ?_⟩
  · have hk := congrArg Subtype.val ((hexagonalCyclicNeighbors u).apply_symm_apply ⟨v, huv⟩)
    exact (by decide : ∀ c : Fin 3, c + 1 ≠ c) k
      ((hexagonalCyclicNeighbors u).injective (Subtype.ext (heq.trans hk.symm)))
  · have := hexagonalGrid_mod_ne_of_adj huv; have := hexagonalGrid_mod_ne_of_adj huw
    have := hexagonalGrid_mod_ne_of_adj hvw
    have := u.mod_ne; have := v.mod_ne; have := w.mod_ne; omega

end HexagonalGrid

/-! ### 3. Trihexagonal / Kagome Grid ($3.6.3.6$, `PaperLib.SimpleGraph.trihexagonalGrid`) -/

section TrihexagonalGrid

/-- Vertex type of the trihexagonal grid $3.6.3.6$, consisting of lattice points
`(a, b) : ℤ × ℤ` with `a % 2 = 0 ∨ b % 2 = 0`. -/
@[ext] structure TrihexagonalVertex : Type where
  /-- Underlying triangular-lattice coordinates. -/
  coords : ℤ × ℤ
  /-- Parity condition `coords.1 % 2 = 0 ∨ coords.2 % 2 = 0`. -/
  even_coord : coords.1 % 2 = 0 ∨ coords.2 % 2 = 0
  deriving DecidableEq
/-- `(0, 0)` witnesses nonemptiness of `PaperLib.SimpleGraph.TrihexagonalVertex`. -/
instance instNonemptyTrihexagonalVertex : Nonempty TrihexagonalVertex := ⟨⟨(0, 0), Or.inl rfl⟩⟩
/-- The trihexagonal (kagome) Archimedean grid $3.6.3.6$, induced on
`coords.1 % 2 = 0 ∨ coords.2 % 2 = 0`. -/
@[expose] def trihexagonalGrid : _root_.SimpleGraph TrihexagonalVertex :=
  triangularLatticeGraph.comap TrihexagonalVertex.coords
/-- Definitional unfolding of `PaperLib.SimpleGraph.trihexagonalGrid`. -/
theorem trihexagonalGrid_def :
    trihexagonalGrid = triangularLatticeGraph.comap TrihexagonalVertex.coords := rfl
@[simp, grind =]
theorem trihexagonalGrid_adj {u v : TrihexagonalVertex} :
    trihexagonalGrid.Adj u v ↔ triangularLatticeGraph.Adj u.coords v.coords := Iff.rfl
/-- Decidable adjacency relation on `PaperLib.SimpleGraph.trihexagonalGrid`. -/
instance instDecidableRelTrihexagonalGridAdj : DecidableRel trihexagonalGrid.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (triangularLatticeGraph.Adj u.coords v.coords))

/-- Euclidean placement of `PaperLib.SimpleGraph.TrihexagonalVertex` in `ℂ`. -/
@[expose] noncomputable def trihexagonalEmbed : TrihexagonalVertex ↪ ℂ :=
  ⟨fun v ↦ triangularLatticeEmbed v.coords,
    fun _ _ h ↦ TrihexagonalVertex.ext (triangularLatticeEmbed.injective h)⟩
/-- Definitional unfolding of `PaperLib.SimpleGraph.trihexagonalEmbed`. -/
theorem trihexagonalEmbed_def :
    trihexagonalEmbed = ⟨fun v ↦ triangularLatticeEmbed v.coords,
      fun _ _ h ↦ TrihexagonalVertex.ext (triangularLatticeEmbed.injective h)⟩ := rfl
@[simp, grind =]
theorem trihexagonalEmbed_apply (v : TrihexagonalVertex) :
    trihexagonalEmbed v = triangularLatticeEmbed v.coords := rfl
/-- `PaperLib.SimpleGraph.trihexagonalEmbed` is a faithful Euclidean unit-distance embedding of
`PaperLib.SimpleGraph.trihexagonalGrid` into `ℂ`. -/
theorem isFaithfulUnitDistEmbedding_trihexagonalGrid :
    IsFaithfulUnitDistEmbedding trihexagonalGrid trihexagonalEmbed :=
  IsFaithfulUnitDistEmbedding.comap isFaithfulUnitDistEmbedding_triangularLatticeGraph
    ⟨TrihexagonalVertex.coords, fun _ _ h ↦ TrihexagonalVertex.ext h⟩

/-- Direction index `m ∈ {0, 1, 2}` (in `Fin 6`) of the deleted `(odd, odd)` hexagon center
`w.coords + triangularStep m`. -/
@[expose] def trihexagonalMissingStep (w : TrihexagonalVertex) : Fin 6 :=
  if w.coords.1 % 2 = 0 then (if w.coords.2 % 2 = 0 then 1 else 0) else 2
/-- Counterclockwise offsets `1, 2, 4, 5` in `Fin 6` around `trihexagonalMissingStep w`. -/
@[expose] def trihexagonalOffset : Fin 4 → Fin 6 | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 5

private lemma trihexagonal_step_exists {w : TrihexagonalVertex} {m : Fin 6}
    (hm : (w.coords + triangularStep m).1 % 2 = 0 ∨ (w.coords + triangularStep m).2 % 2 = 0) :
    ∃ a : Fin 4, m = trihexagonalMissingStep w + trihexagonalOffset a := by
  have hr : (w.coords.1 % 2 = 0 ∧ w.coords.2 % 2 = 0) ∨
      (w.coords.1 % 2 = 0 ∧ w.coords.2 % 2 = 1) ∨
      (w.coords.1 % 2 = 1 ∧ w.coords.2 % 2 = 0) := by have := w.even_coord; omega
  rcases hr with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> fin_cases m <;>
    simp only [triangularStep, Prod.fst_add, Prod.snd_add] at hm <;>
    first | omega | (simp only [trihexagonalMissingStep, hx, hy, ↓reduceIte,
      show ¬(1 : ℤ) = 0 by decide]; decide)

/-- Counterclockwise cyclic neighbor equivalence `Fin 4 ≃ trihexagonalGrid.neighborSet w`. -/
@[expose] def trihexagonalCyclicNeighbors (w : TrihexagonalVertex) :
    Fin 4 ≃ trihexagonalGrid.neighborSet w where
  toFun a :=
    ⟨⟨w.coords + triangularStep (trihexagonalMissingStep w + trihexagonalOffset a), by
      have hw := w.even_coord
      by_cases hx : w.coords.1 % 2 = 0
      · by_cases hy : w.coords.2 % 2 = 0 <;> fin_cases a <;>
          simp [trihexagonalMissingStep, hx, hy, trihexagonalOffset, triangularStep] <;> omega
      · have hy : w.coords.2 % 2 = 0 := hw.resolve_left hx; fin_cases a <;>
          simp [trihexagonalMissingStep, hx, hy, trihexagonalOffset, triangularStep] <;> omega⟩,
      triangularLatticeGraph_adj_add_triangularStep w.coords _⟩
  invFun u := match triangularStepIndex (u.val.coords - w.coords) - trihexagonalMissingStep w with
    | 0 | 1 => 0 | 2 | 3 => 1 | 4 => 2 | 5 => 3
  left_inv a := by
    dsimp only; rw [add_sub_cancel_left, triangularStepIndex_triangularStep, add_sub_cancel_left]
    fin_cases a <;> rfl
  right_inv u := by
    obtain ⟨m, hm⟩ :=
      triangularLatticeGraph_adj_iff_exists_triangularStep.mp (trihexagonalGrid_adj.mp u.property)
    obtain ⟨a, rfl⟩ := trihexagonal_step_exists (hm ▸ u.val.even_coord)
    apply Subtype.ext; apply TrihexagonalVertex.ext; dsimp only
    rw [show u.val.coords - w.coords = _ from hm ▸ add_sub_cancel_left w.coords _,
      triangularStepIndex_triangularStep, add_sub_cancel_left, hm]
    fin_cases a <;> rfl
@[simp, grind =]
theorem trihexagonalCyclicNeighbors_apply_coe (w : TrihexagonalVertex) (a : Fin 4) :
    (trihexagonalCyclicNeighbors w a).val.coords =
      w.coords + triangularStep (trihexagonalMissingStep w + trihexagonalOffset a) := rfl
/-- Local finiteness of `PaperLib.SimpleGraph.trihexagonalGrid`, witnessed by
`trihexagonalCyclicNeighbors`. -/
instance instLocallyFiniteTrihexagonalGrid : trihexagonalGrid.LocallyFinite :=
  fun w ↦ Fintype.ofEquiv (Fin 4) (trihexagonalCyclicNeighbors w)
/-- Every vertex of `PaperLib.SimpleGraph.trihexagonalGrid` has degree `4`. -/
@[simp]
theorem trihexagonalGrid_degree (w : TrihexagonalVertex) : trihexagonalGrid.degree w = 4 := by
  rw [← card_neighborSet_eq_degree]
  exact (Fintype.card_congr (trihexagonalCyclicNeighbors w)).symm.trans (Fintype.card_fin 4)
/-- The trihexagonal grid `PaperLib.SimpleGraph.trihexagonalGrid` is $4$-regular. -/
theorem isRegularOfDegree_trihexagonalGrid : trihexagonalGrid.IsRegularOfDegree 4 :=
  trihexagonalGrid_degree

/-- Opposite-triangle neighborhood partition in `PaperLib.SimpleGraph.trihexagonalGrid`: among the
four counterclockwise neighbors of `w`, `{0, 1}` and `{2, 3}` are the unique adjacent pairs. -/
theorem adj_trihexagonalCyclicNeighbors_iff (w : TrihexagonalVertex) (a b : Fin 4) :
    trihexagonalGrid.Adj (trihexagonalCyclicNeighbors w a).val
      (trihexagonalCyclicNeighbors w b).val ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by
  rw [trihexagonalGrid_adj, triangularLatticeGraph_adj, triangularDist_def,
    trihexagonalCyclicNeighbors_apply_coe, trihexagonalCyclicNeighbors_apply_coe,
    add_sub_add_left_eq_sub, triangularNorm_sub_triangularStep_eq_one_iff,
    add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  fin_cases a <;> fin_cases b <;> decide

/-- Even-sublattice translation `p ↦ p + (2 * d.1, 2 * d.2)` on
`PaperLib.SimpleGraph.trihexagonalGrid`. -/
@[expose] def trihexagonalShiftIso (d : ℤ × ℤ) : trihexagonalGrid ≃g trihexagonalGrid where
  toFun v := ⟨v.coords + (2 * d.1, 2 * d.2),
    v.even_coord.imp (fun _ ↦ by dsimp; omega) (fun _ ↦ by dsimp; omega)⟩
  invFun v := ⟨v.coords - (2 * d.1, 2 * d.2),
    v.even_coord.imp (fun _ ↦ by dsimp; omega) (fun _ ↦ by dsimp; omega)⟩
  left_inv v := TrihexagonalVertex.ext (add_sub_cancel_right v.coords _)
  right_inv v := TrihexagonalVertex.ext (sub_add_cancel v.coords _)
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk, trihexagonalGrid_adj, triangularLatticeGraph_adj,
      triangularDist_add_right, implies_true]
@[simp, grind =]
theorem trihexagonalShiftIso_apply_coe (d : ℤ × ℤ) (v : TrihexagonalVertex) :
    (trihexagonalShiftIso d v).coords = v.coords + (2 * d.1, 2 * d.2) := rfl

private def trihexagonalRot60Iso : trihexagonalGrid ≃g trihexagonalGrid where
  toFun v := ⟨(1 + v.coords.1 - v.coords.2, v.coords.1), by
    by_cases hx : v.coords.1 % 2 = 0
    · exact Or.inr hx
    · have := v.even_coord.resolve_left hx; exact Or.inl (by omega)⟩
  invFun v := ⟨(v.coords.2, 1 + v.coords.2 - v.coords.1), by
    by_cases hy : v.coords.2 % 2 = 0
    · exact Or.inl hy
    · have := v.even_coord.resolve_right hy; exact Or.inr (by omega)⟩
  left_inv v := TrihexagonalVertex.ext (by ext <;> simp)
  right_inv v := TrihexagonalVertex.ext (by ext <;> simp)
  map_rel_iff' {u v} := by
    change triangularDist (1 + u.coords.1 - u.coords.2, u.coords.1)
        (1 + v.coords.1 - v.coords.2, v.coords.1) = 1 ↔ triangularDist u.coords v.coords = 1
    rw [triangularDist_def, triangularDist_def]
    have hdiff : (1 + u.coords.1 - u.coords.2, u.coords.1) -
        (1 + v.coords.1 - v.coords.2, v.coords.1) = triangularLatticeRot60 (u.coords - v.coords) :=
      Prod.ext (by simp [triangularLatticeRot60_def]; omega) (by simp [triangularLatticeRot60_def])
    rw [hdiff, triangularNorm_triangularLatticeRot60]
private def trihexagonalNegIso : trihexagonalGrid ≃g trihexagonalGrid where
  toFun v := ⟨-v.coords, v.even_coord.imp (fun _ ↦ by dsimp; omega) (fun _ ↦ by dsimp; omega)⟩
  invFun v := ⟨-v.coords, v.even_coord.imp (fun _ ↦ by dsimp; omega) (fun _ ↦ by dsimp; omega)⟩
  left_inv v := TrihexagonalVertex.ext (neg_neg v.coords)
  right_inv v := TrihexagonalVertex.ext (neg_neg v.coords)
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk, trihexagonalGrid_adj, triangularLatticeGraph_adj,
      triangularDist_neg, implies_true]
private def trihexagonalSwapIso : trihexagonalGrid ≃g trihexagonalGrid where
  toFun v := ⟨v.coords.swap, v.even_coord.symm⟩
  invFun v := ⟨v.coords.swap, v.even_coord.symm⟩
  left_inv v := TrihexagonalVertex.ext (Prod.swap_swap v.coords)
  right_inv v := TrihexagonalVertex.ext (Prod.swap_swap v.coords)
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk, trihexagonalGrid_adj, triangularLatticeGraph_adj,
      triangularDist_swap, implies_true]
private def IsTrihexagonalDihedral (φ : trihexagonalGrid ≃g trihexagonalGrid) : Prop :=
  ∀ w : TrihexagonalVertex, ∀ a b : Fin 4,
    (cycleGraph 4).Adj (truncationAutPerm trihexagonalCyclicNeighbors φ w a)
      (truncationAutPerm trihexagonalCyclicNeighbors φ w b) ↔ (cycleGraph 4).Adj a b
private lemma isTrihexagonalDihedral_trans {φ ψ : trihexagonalGrid ≃g trihexagonalGrid}
    (hφ : IsTrihexagonalDihedral φ) (hψ : IsTrihexagonalDihedral ψ) :
    IsTrihexagonalDihedral (φ.trans ψ) := fun w a b ↦ by
  rw [truncationAutPerm_trans, truncationAutPerm_trans, hψ (φ w), hφ w]
private lemma isTrihexagonalDihedral_symm {φ : trihexagonalGrid ≃g trihexagonalGrid}
    (hφ : IsTrihexagonalDihedral φ) : IsTrihexagonalDihedral φ.symm := fun w a b ↦ by
  rw [truncationAutPerm_symm_eq, truncationAutPerm_symm_eq]
  have h := hφ (φ.symm w) ((truncationAutPerm trihexagonalCyclicNeighbors φ (φ.symm w)).symm a)
    ((truncationAutPerm trihexagonalCyclicNeighbors φ (φ.symm w)).symm b)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h; exact h.symm
private lemma truncationAutPerm_trihexagonal_eq {φ : trihexagonalGrid ≃g trihexagonalGrid}
    {w : TrihexagonalVertex} {a b : Fin 4}
    (h : (φ (trihexagonalCyclicNeighbors w a).val).coords =
      (trihexagonalCyclicNeighbors (φ w) b).val.coords) :
    truncationAutPerm trihexagonalCyclicNeighbors φ w a = b :=
  (trihexagonalCyclicNeighbors (φ w)).injective (Subtype.ext (TrihexagonalVertex.ext
    ((congrArg TrihexagonalVertex.coords
      (truncationAutPerm_apply trihexagonalCyclicNeighbors φ w a)).trans h)))

private lemma isTrihexagonalDihedral_shift (d : ℤ × ℤ) :
    IsTrihexagonalDihedral (trihexagonalShiftIso d) := by
  have hp : ∀ w a, truncationAutPerm trihexagonalCyclicNeighbors (trihexagonalShiftIso d) w a = a :=
    fun w a ↦ truncationAutPerm_trihexagonal_eq (by
      rw [trihexagonalShiftIso_apply_coe, trihexagonalCyclicNeighbors_apply_coe,
        trihexagonalCyclicNeighbors_apply_coe, trihexagonalShiftIso_apply_coe]
      have hm : trihexagonalMissingStep (trihexagonalShiftIso d w) = trihexagonalMissingStep w := by
        simp only [trihexagonalMissingStep, trihexagonalShiftIso_apply_coe, Prod.fst_add,
          Prod.snd_add, show (w.coords.1 + 2 * d.1) % 2 = w.coords.1 % 2 by omega,
          show (w.coords.2 + 2 * d.2) % 2 = w.coords.2 % 2 by omega]
      rw [hm]; exact Prod.ext (by simp; ring) (by simp; ring))
  exact fun w a b ↦ by rw [hp, hp]

private lemma truncationAutPerm_trihexagonalNegIso (w : TrihexagonalVertex) (a : Fin 4) :
    truncationAutPerm trihexagonalCyclicNeighbors trihexagonalNegIso w a = a + 2 :=
  truncationAutPerm_trihexagonal_eq (by
    change -(trihexagonalCyclicNeighbors w a).val.coords =
      (trihexagonalCyclicNeighbors (trihexagonalNegIso w) (a + 2)).val.coords
    rw [trihexagonalCyclicNeighbors_apply_coe, trihexagonalCyclicNeighbors_apply_coe, neg_add,
      neg_triangularStep]
    have hm : trihexagonalMissingStep (trihexagonalNegIso w) = trihexagonalMissingStep w := by
      change (if (-w.coords.1) % 2 = 0 then (if (-w.coords.2) % 2 = 0 then 1 else 0) else 2) = _
      simp only [trihexagonalMissingStep,
        show ((-w.coords.1) % 2 = 0) = (w.coords.1 % 2 = 0) from propext (by omega),
        show ((-w.coords.2) % 2 = 0) = (w.coords.2 % 2 = 0) from propext (by omega)]
    have hoff : trihexagonalMissingStep w + trihexagonalOffset a + 3 =
        trihexagonalMissingStep w + trihexagonalOffset (a + 2) := by
      rw [add_assoc]; congr 1; fin_cases a <;> rfl
    rw [hm, hoff]; rfl)
private lemma truncationAutPerm_trihexagonalSwapIso (w : TrihexagonalVertex) (a : Fin 4) :
    truncationAutPerm trihexagonalCyclicNeighbors trihexagonalSwapIso w a = 3 - a :=
  truncationAutPerm_trihexagonal_eq (by
    change (trihexagonalCyclicNeighbors w a).val.coords.swap =
      (trihexagonalCyclicNeighbors (trihexagonalSwapIso w) (3 - a)).val.coords
    rw [trihexagonalCyclicNeighbors_apply_coe, trihexagonalCyclicNeighbors_apply_coe,
      Prod.swap_add, swap_triangularStep]
    have hm : 2 - trihexagonalMissingStep w = trihexagonalMissingStep (trihexagonalSwapIso w) := by
      dsimp only [trihexagonalMissingStep, trihexagonalSwapIso]
      by_cases hx : w.coords.1 % 2 = 0
      · by_cases hy : w.coords.2 % 2 = 0 <;> simp [hx, hy]
      · simp [hx, w.even_coord.resolve_left hx]
    have hoff : 2 - (trihexagonalMissingStep w + trihexagonalOffset a) =
        (2 - trihexagonalMissingStep w) + trihexagonalOffset (3 - a) := by
      have ha : -trihexagonalOffset a = trihexagonalOffset (3 - a) := by fin_cases a <;> rfl
      rw [sub_add_eq_sub_sub, sub_eq_add_neg (2 - _), ha]
    rw [hoff, hm]; rfl)
private lemma isTrihexagonalDihedral_rot60 : IsTrihexagonalDihedral trihexagonalRot60Iso := by
  intro w a b
  have hrot_step : ∀ s : Fin 6, ((1 + (w.coords + triangularStep s).1 -
      (w.coords + triangularStep s).2, (w.coords + triangularStep s).1) : ℤ × ℤ) =
      (1 + w.coords.1 - w.coords.2, w.coords.1) + triangularStep (s + 1) := fun s ↦ by
    rw [← triangularLatticeRot60_triangularStep]
    exact Prod.ext (by simp [triangularLatticeRot60_def]; omega)
      (by simp [triangularLatticeRot60_def])
  have hperm : ∀ c : Fin 4, truncationAutPerm trihexagonalCyclicNeighbors trihexagonalRot60Iso w c =
      if w.coords.1 % 2 = 0 then c else c + 2 := fun c ↦
    truncationAutPerm_trihexagonal_eq (by
      change (1 + (trihexagonalCyclicNeighbors w c).val.coords.1 -
          (trihexagonalCyclicNeighbors w c).val.coords.2,
          (trihexagonalCyclicNeighbors w c).val.coords.1) =
        (trihexagonalCyclicNeighbors (trihexagonalRot60Iso w) _).val.coords
      rw [trihexagonalCyclicNeighbors_apply_coe, trihexagonalCyclicNeighbors_apply_coe, hrot_step]
      change _ = (1 + w.coords.1 - w.coords.2, w.coords.1) + _
      by_cases hx : w.coords.1 % 2 = 0
      · by_cases hy : w.coords.2 % 2 = 0 <;> (fin_cases c <;>
          simp [trihexagonalMissingStep, trihexagonalRot60Iso, hx, hy, trihexagonalOffset,
            show ((1 + w.coords.1 - w.coords.2) % 2 = 0) ↔ (w.coords.2 % 2 ≠ 0) by omega])
      · have hy : w.coords.2 % 2 = 0 := w.even_coord.resolve_left hx
        have h2 : (1 + w.coords.1 - w.coords.2) % 2 = 0 := by omega
        fin_cases c <;>
          simp [trihexagonalMissingStep, trihexagonalRot60Iso, hx, h2, trihexagonalOffset])
  rw [hperm a, hperm b]
  by_cases hx : w.coords.1 % 2 = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte]; fin_cases a <;> fin_cases b <;> decide

private lemma exists_trihexagonalDihedral_from_origin (x : TrihexagonalVertex × Fin 4) :
    ∃ φ : trihexagonalGrid ≃g trihexagonalGrid,
      IsTrihexagonalDihedral φ ∧ φ ⟨(0, 0), Or.inl rfl⟩ = x.1 ∧
      truncationAutPerm trihexagonalCyclicNeighbors φ ⟨(0, 0), Or.inl rfl⟩ 0 = x.2 := by
  let w₀ : TrihexagonalVertex := ⟨(0, 0), Or.inl rfl⟩
  have hneg : IsTrihexagonalDihedral trihexagonalNegIso := fun w a b ↦ by
    rw [truncationAutPerm_trihexagonalNegIso, truncationAutPerm_trihexagonalNegIso]
    fin_cases a <;> fin_cases b <;> decide
  have hswap : IsTrihexagonalDihedral trihexagonalSwapIso := fun w a b ↦ by
    rw [truncationAutPerm_trihexagonalSwapIso, truncationAutPerm_trihexagonalSwapIso]
    fin_cases a <;> fin_cases b <;> decide
  have hvert : ∃ ψ : trihexagonalGrid ≃g trihexagonalGrid, IsTrihexagonalDihedral ψ ∧ ψ w₀ = x.1 :=
    by
    by_cases hx1 : x.1.coords.1 % 2 = 0
    · by_cases hx2 : x.1.coords.2 % 2 = 0
      · exact ⟨trihexagonalShiftIso (x.1.coords.1 / 2, x.1.coords.2 / 2),
          isTrihexagonalDihedral_shift _,
          TrihexagonalVertex.ext (by ext <;> simp [w₀] <;> omega)⟩
      · exact ⟨(trihexagonalRot60Iso.trans trihexagonalRot60Iso).trans
            (trihexagonalShiftIso (x.1.coords.1 / 2 - 1, (x.1.coords.2 - 1) / 2)),
          isTrihexagonalDihedral_trans (isTrihexagonalDihedral_trans
            isTrihexagonalDihedral_rot60 isTrihexagonalDihedral_rot60)
            (isTrihexagonalDihedral_shift _),
          TrihexagonalVertex.ext (by ext <;> simp [w₀, trihexagonalRot60Iso] <;> omega)⟩
    · have hx2 : x.1.coords.2 % 2 = 0 := x.1.even_coord.resolve_left hx1
      exact ⟨trihexagonalRot60Iso.trans (trihexagonalShiftIso
          ((x.1.coords.1 - 1) / 2, x.1.coords.2 / 2)),
        isTrihexagonalDihedral_trans isTrihexagonalDihedral_rot60 (isTrihexagonalDihedral_shift _),
        TrihexagonalVertex.ext (by ext <;> simp [w₀, trihexagonalRot60Iso] <;> omega)⟩
  obtain ⟨ψ, hψ_dih, hψ_w⟩ := hvert
  have hstab : ∀ a' : Fin 4, ∃ α : trihexagonalGrid ≃g trihexagonalGrid,
      IsTrihexagonalDihedral α ∧ α w₀ = w₀ ∧
      truncationAutPerm trihexagonalCyclicNeighbors α w₀ 0 = a' := fun a' ↦ by
    fin_cases a'
    · exact ⟨Iso.refl, fun w a b ↦ by rw [truncationAutPerm_refl, truncationAutPerm_refl], rfl,
        truncationAutPerm_refl trihexagonalCyclicNeighbors w₀ 0⟩
    · exact ⟨trihexagonalNegIso.trans trihexagonalSwapIso, isTrihexagonalDihedral_trans hneg hswap,
        TrihexagonalVertex.ext rfl, by rw [truncationAutPerm_trans,
          truncationAutPerm_trihexagonalNegIso, truncationAutPerm_trihexagonalSwapIso]; rfl⟩
    · exact ⟨trihexagonalNegIso, hneg, TrihexagonalVertex.ext rfl,
        truncationAutPerm_trihexagonalNegIso w₀ 0⟩
    · exact ⟨trihexagonalSwapIso, hswap, TrihexagonalVertex.ext rfl,
        truncationAutPerm_trihexagonalSwapIso w₀ 0⟩
  obtain ⟨α, hα_dih, hα_w, hα_a⟩ :=
    hstab ((truncationAutPerm trihexagonalCyclicNeighbors ψ w₀).symm x.2)
  refine ⟨α.trans ψ, isTrihexagonalDihedral_trans hα_dih hψ_dih,
    by change ψ (α w₀) = x.1; rw [hα_w, hψ_w], ?_⟩
  rw [truncationAutPerm_trans, hα_w, hα_a, Equiv.apply_symm_apply]

/-- Dihedral dart-transitivity of `PaperLib.SimpleGraph.trihexagonalGrid` wrt
`trihexagonalCyclicNeighbors`, in the exact form consumed by
`PaperLib.SimpleGraph.isVertexTransitive_truncation`. -/
theorem exists_trihexagonalAut_truncationAutPerm (x y : TrihexagonalVertex × Fin 4) :
    ∃ φ : trihexagonalGrid ≃g trihexagonalGrid,
      (∀ w : TrihexagonalVertex, ∀ a b : Fin 4,
        (cycleGraph 4).Adj (truncationAutPerm trihexagonalCyclicNeighbors φ w a)
          (truncationAutPerm trihexagonalCyclicNeighbors φ w b) ↔ (cycleGraph 4).Adj a b) ∧
      φ x.1 = y.1 ∧ truncationAutPerm trihexagonalCyclicNeighbors φ x.1 x.2 = y.2 := by
  obtain ⟨φ₁, hφ₁_dih, hφ₁_w, hφ₁_a⟩ := exists_trihexagonalDihedral_from_origin x
  obtain ⟨φ₂, hφ₂_dih, hφ₂_w, hφ₂_a⟩ := exists_trihexagonalDihedral_from_origin y
  refine ⟨φ₁.symm.trans φ₂, isTrihexagonalDihedral_trans (isTrihexagonalDihedral_symm hφ₁_dih)
    hφ₂_dih, by change φ₂ (φ₁.symm x.1) = y.1; rw [← hφ₁_w, φ₁.symm_apply_apply, hφ₂_w], ?_⟩
  rw [truncationAutPerm_trans, truncationAutPerm_symm_eq,
    show φ₁.symm x.1 = ⟨(0, 0), Or.inl rfl⟩ by rw [← hφ₁_w, φ₁.symm_apply_apply],
    ← hφ₁_a, Equiv.symm_apply_apply, hφ₂_a]

/-- The trihexagonal grid `PaperLib.SimpleGraph.trihexagonalGrid` is vertex-transitive. -/
theorem isVertexTransitive_trihexagonalGrid : trihexagonalGrid.IsVertexTransitive := by
  rw [isVertexTransitive_iff]; intro u v
  obtain ⟨φ, _, hφ, _⟩ := exists_trihexagonalAut_truncationAutPerm (u, 0) (v, 0); exact ⟨φ, hφ⟩

/-- The trihexagonal grid `PaperLib.SimpleGraph.trihexagonalGrid` is connected. -/
theorem connected_trihexagonalGrid : trihexagonalGrid.Connected := by
  let w₀ : TrihexagonalVertex := ⟨(0, 0), Or.inl rfl⟩
  have hx0 : ∀ x : ℤ, trihexagonalGrid.Reachable w₀ ⟨(x, 0), Or.inr rfl⟩ :=
    reachable_int_of_step (fun k : ℤ ↦ (⟨(k, 0), Or.inr rfl⟩ : TrihexagonalVertex)) fun k ↦
      (comap_adj_of_sub TrihexagonalVertex.coords (d := (-1, 0)) (by ext <;> simp)
        (by decide)).reachable
  have heven : ∀ (x y : ℤ) (hx : x % 2 = 0), trihexagonalGrid.Reachable w₀ ⟨(x, y), Or.inl hx⟩ :=
    fun x y hx ↦ (hx0 x).trans (reachable_int_of_step
      (fun k : ℤ ↦ (⟨(x, k), Or.inl hx⟩ : TrihexagonalVertex)) (fun k ↦ (comap_adj_of_sub
        TrihexagonalVertex.coords (d := (0, -1)) (by ext <;> simp) (by decide)).reachable) y)
  have h0 : ∀ v : TrihexagonalVertex, trihexagonalGrid.Reachable w₀ v := fun v ↦ by
    by_cases hx : v.coords.1 % 2 = 0
    · exact heven v.coords.1 v.coords.2 hx
    · exact (heven (v.coords.1 - 1) v.coords.2 (by omega)).trans (comap_adj_of_sub
        TrihexagonalVertex.coords (d := (-1, 0)) (by ext <;> simp) (by decide)).reachable
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- The trihexagonal grid `PaperLib.SimpleGraph.trihexagonalGrid` is twin-free. -/
theorem isClosedTwinFree_trihexagonalGrid : trihexagonalGrid.IsClosedTwinFree := by
  refine isClosedTwinFree_of_exists_adj_not_adj fun u v huv ↦ ?_
  obtain ⟨m, hm⟩ :=
    triangularLatticeGraph_adj_iff_exists_triangularStep.mp (trihexagonalGrid_adj.mp huv)
  let w : TrihexagonalVertex := ⟨u.coords - triangularStep m,
    (hm ▸ v.even_coord).imp (fun h1 ↦ by simp only [Prod.fst_add, Prod.fst_sub] at h1 ⊢; omega)
      (fun h2 ↦ by simp only [Prod.snd_add, Prod.snd_sub] at h2 ⊢; omega)⟩
  refine ⟨w, comap_adj_of_sub TrihexagonalVertex.coords (sub_sub_cancel u.coords _)
      (triangularNorm_triangularStep m), fun heq ↦ ?_, ?_⟩
  · have hval := (congrArg TrihexagonalVertex.coords heq).trans hm
    have h1 := congrArg Prod.fst hval; have h2 := congrArg Prod.snd hval
    fin_cases m <;> simp [w, triangularStep] at h1 h2 <;> omega
  · rw [trihexagonalGrid_adj, triangularLatticeGraph_adj, triangularDist_def,
      show v.coords - w.coords = triangularStep m + triangularStep m by
        change v.coords - (u.coords - _) = _; rw [hm]; ext <;> simp]
    fin_cases m <;> decide

/-- Periodic model equivalence `((ℤ × ℤ) × Fin 3) ≃ TrihexagonalVertex` sending
`0 ↦ (2 * a, 2 * b)`, `1 ↦ (2 * a + 1, 2 * b)`, and `2 ↦ (2 * a, 2 * b + 1)`. -/
@[expose] def trihexagonalPeriodicEquiv : ((ℤ × ℤ) × Fin 3) ≃ TrihexagonalVertex where
  toFun x := ⟨match x.2 with
    | 0 => (2 * x.1.1, 2 * x.1.2) | 1 => (2 * x.1.1 + 1, 2 * x.1.2)
    | 2 => (2 * x.1.1, 2 * x.1.2 + 1), by
    rcases x with ⟨⟨a, b⟩, k⟩; fin_cases k <;> dsimp <;>
      [exact Or.inl (by omega); exact Or.inr (by omega); exact Or.inl (by omega)]⟩
  invFun v := ((v.coords.1 / 2, v.coords.2 / 2),
    if v.coords.1 % 2 = 0 then (if v.coords.2 % 2 = 0 then 0 else 2) else 1)
  left_inv x := by
    rcases x with ⟨⟨a, b⟩, k⟩
    fin_cases k <;> exact Prod.ext (Prod.ext (by dsimp; omega) (by dsimp; omega))
      (by dsimp; split_ifs <;> first | rfl | omega)
  right_inv v := by
    apply TrihexagonalVertex.ext; by_cases hx : v.coords.1 % 2 = 0
    · by_cases hy : v.coords.2 % 2 = 0 <;>
        exact Prod.ext (by simp [hx, hy]; omega) (by simp [hx, hy]; omega)
    · have := v.even_coord.resolve_left hx; ext <;> simp [hx] <;> omega
@[simp, grind =]
theorem trihexagonalPeriodicEquiv_apply_coe (x : (ℤ × ℤ) × Fin 3) :
    (trihexagonalPeriodicEquiv x).coords = match x.2 with
      | 0 => (2 * x.1.1, 2 * x.1.2) | 1 => (2 * x.1.1 + 1, 2 * x.1.2)
      | 2 => (2 * x.1.1, 2 * x.1.2 + 1) := rfl
/-- Shifting `(a, b)` by `t` in `trihexagonalPeriodicEquiv` corresponds to
`trihexagonalShiftIso t`. -/
@[simp]
theorem trihexagonalPeriodicEquiv_add (p t : ℤ × ℤ) (k : Fin 3) :
    trihexagonalPeriodicEquiv (p + t, k) =
      trihexagonalShiftIso t (trihexagonalPeriodicEquiv (p, k)) := by
  apply TrihexagonalVertex.ext; fin_cases k <;> exact Prod.ext (by simp; ring) (by simp; ring)

end TrihexagonalGrid

/-! ### 4. Snub Hexagonal Grid ($3^4.6$, `PaperLib.SimpleGraph.snubHexagonalGrid`) -/

section SnubHexagonalGrid

/-- Vertex type of the snub hexagonal grid $3^4.6$, consisting of lattice points
`(a, b) : ℤ × ℤ` with `(2 * a + b) % 7 ≠ 0`. -/
@[ext] structure SnubHexagonalVertex : Type where
  /-- Underlying triangular-lattice coordinates. -/
  coords : ℤ × ℤ
  /-- Modular exclusion condition `(2 * coords.1 + coords.2) % 7 ≠ 0`. -/
  mod_ne : (2 * coords.1 + coords.2) % 7 ≠ 0
  deriving DecidableEq
/-- `(1, 0)` witnesses nonemptiness of `PaperLib.SimpleGraph.SnubHexagonalVertex`. -/
instance instNonemptySnubHexagonalVertex : Nonempty SnubHexagonalVertex := ⟨⟨(1, 0), by decide⟩⟩
/-- The chiral snub hexagonal Archimedean grid $3^4.6$, induced on
`(2 * coords.1 + coords.2) % 7 ≠ 0`. -/
@[expose] def snubHexagonalGrid : _root_.SimpleGraph SnubHexagonalVertex :=
  triangularLatticeGraph.comap SnubHexagonalVertex.coords
/-- Definitional unfolding of `PaperLib.SimpleGraph.snubHexagonalGrid`. -/
theorem snubHexagonalGrid_def :
    snubHexagonalGrid = triangularLatticeGraph.comap SnubHexagonalVertex.coords := rfl
@[simp, grind =]
theorem snubHexagonalGrid_adj {u v : SnubHexagonalVertex} :
    snubHexagonalGrid.Adj u v ↔ triangularLatticeGraph.Adj u.coords v.coords := Iff.rfl
/-- Decidable adjacency relation on `PaperLib.SimpleGraph.snubHexagonalGrid`. -/
instance instDecidableRelSnubHexagonalGridAdj : DecidableRel snubHexagonalGrid.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (triangularLatticeGraph.Adj u.coords v.coords))

/-- Euclidean placement of `PaperLib.SimpleGraph.SnubHexagonalVertex` in `ℂ`. -/
@[expose] noncomputable def snubHexagonalEmbed : SnubHexagonalVertex ↪ ℂ :=
  ⟨fun v ↦ triangularLatticeEmbed v.coords,
    fun _ _ h ↦ SnubHexagonalVertex.ext (triangularLatticeEmbed.injective h)⟩
/-- Definitional unfolding of `PaperLib.SimpleGraph.snubHexagonalEmbed`. -/
theorem snubHexagonalEmbed_def :
    snubHexagonalEmbed = ⟨fun v ↦ triangularLatticeEmbed v.coords,
      fun _ _ h ↦ SnubHexagonalVertex.ext (triangularLatticeEmbed.injective h)⟩ := rfl
@[simp, grind =]
theorem snubHexagonalEmbed_apply (v : SnubHexagonalVertex) :
    snubHexagonalEmbed v = triangularLatticeEmbed v.coords := rfl
/-- `PaperLib.SimpleGraph.snubHexagonalEmbed` is a faithful Euclidean unit-distance embedding of
`PaperLib.SimpleGraph.snubHexagonalGrid` into `ℂ`. -/
theorem isFaithfulUnitDistEmbedding_snubHexagonalGrid :
    IsFaithfulUnitDistEmbedding snubHexagonalGrid snubHexagonalEmbed :=
  IsFaithfulUnitDistEmbedding.comap isFaithfulUnitDistEmbedding_triangularLatticeGraph
    ⟨SnubHexagonalVertex.coords, fun _ _ h ↦ SnubHexagonalVertex.ext h⟩

/-- Unique direction `m : Fin 6` from `v : SnubHexagonalVertex` to the center `v.coords + d_m` of
its incident unit hexagon in `{(x, y) | (2 * x + y) % 7 = 0}`. -/
@[expose] def snubHexagonalCenterIndex (v : SnubHexagonalVertex) : Fin 6 :=
  let r := (2 * v.coords.1 + v.coords.2) % 7
  if r = 1 then 5 else if r = 2 then 3 else if r = 3 then 4
  else if r = 4 then 1 else if r = 5 then 0 else 2
/-- A unit-step neighbor `v.coords + triangularStep n` lies in `(2 * x + y) % 7 = 0` iff
`n = snubHexagonalCenterIndex v`. -/
theorem snubHexagonalCenterIndex_eq_iff (v : SnubHexagonalVertex) (n : Fin 6) :
    (2 * (v.coords + triangularStep n).1 + (v.coords + triangularStep n).2) % 7 = 0 ↔
      n = snubHexagonalCenterIndex v := by
  have hv := v.mod_ne; rw [Fin.ext_iff]; dsimp only [snubHexagonalCenterIndex]
  fin_cases n <;> simp only [triangularStep, Prod.fst_add, Prod.snd_add] <;>
    split_ifs <;> simp_all <;> omega
/-- Stepping along `snubHexagonalCenterIndex v` from `v` lands in `(2 * x + y) % 7 = 0`. -/
theorem snubHexagonalCenterIndex_spec (v : SnubHexagonalVertex) :
    (2 * (v.coords + triangularStep (snubHexagonalCenterIndex v)).1 +
      (v.coords + triangularStep (snubHexagonalCenterIndex v)).2) % 7 = 0 :=
  (snubHexagonalCenterIndex_eq_iff v (snubHexagonalCenterIndex v)).mpr rfl
/-- The center `u₀(v) = v.coords + triangularStep (snubHexagonalCenterIndex v)` of the unique
unit hexagon incident to `v : SnubHexagonalVertex`. -/
@[expose] def snubHexagonalCenter (v : SnubHexagonalVertex) : ℤ × ℤ :=
  v.coords + triangularStep (snubHexagonalCenterIndex v)
/-- Definitional unfolding of `PaperLib.SimpleGraph.snubHexagonalCenter`. -/
theorem snubHexagonalCenter_def (v : SnubHexagonalVertex) :
    snubHexagonalCenter v = v.coords + triangularStep (snubHexagonalCenterIndex v) := rfl

/-- The `i`-th counterclockwise neighbor (`i : Fin 5`) of `v : SnubHexagonalVertex` in
`PaperLib.SimpleGraph.snubHexagonalGrid`, starting immediately counterclockwise after
`snubHexagonalCenter v`. -/
@[expose] def snubHexagonalNeighbor (v : SnubHexagonalVertex) (i : Fin 5) : SnubHexagonalVertex :=
  ⟨v.coords + triangularStep (snubHexagonalCenterIndex v + ⟨i.val + 1, by omega⟩), by
    rw [ne_eq, snubHexagonalCenterIndex_eq_iff]; intro heq
    have hi : (⟨i.val + 1, by omega⟩ : Fin 6) = 0 := add_left_cancel (heq.trans (add_zero _).symm)
    fin_cases i <;> simp at hi⟩
@[simp, grind =]
theorem snubHexagonalNeighbor_apply_coe (v : SnubHexagonalVertex) (i : Fin 5) :
    (snubHexagonalNeighbor v i).coords =
      v.coords + triangularStep (snubHexagonalCenterIndex v + ⟨i.val + 1, by omega⟩) := rfl
/-- The five counterclockwise neighbors of `v` in `PaperLib.SimpleGraph.snubHexagonalGrid` are
pairwise distinct. -/
theorem snubHexagonalNeighbor_injective (v : SnubHexagonalVertex) :
    Function.Injective (snubHexagonalNeighbor v) := fun i j hij ↦ by
  have hfin : (⟨i.val + 1, by omega⟩ : Fin 6) = ⟨j.val + 1, by omega⟩ := add_left_cancel
    (triangularStep_injective (add_left_cancel (congrArg SnubHexagonalVertex.coords hij)))
  have hval : i.val + 1 = j.val + 1 := congrArg Fin.val hfin
  exact Fin.ext (by omega)

/-- Two vertices `v, w : SnubHexagonalVertex` are adjacent in
`PaperLib.SimpleGraph.snubHexagonalGrid` iff `w = snubHexagonalNeighbor v i` for some
`i : Fin 5`. -/
theorem adj_snubHexagonal_iff_exists_neighbor {v w : SnubHexagonalVertex} :
    snubHexagonalGrid.Adj v w ↔ ∃ i : Fin 5, w = snubHexagonalNeighbor v i := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ :=
      triangularLatticeGraph_adj_iff_exists_triangularStep.mp (snubHexagonalGrid_adj.mp h)
    have hne : n ≠ snubHexagonalCenterIndex v := fun heq ↦ by
      have h0 := (snubHexagonalCenterIndex_eq_iff v n).mpr heq; rw [← hn] at h0; exact w.mod_ne h0
    let d : Fin 6 := n - snubHexagonalCenterIndex v
    have hd_pos : 1 ≤ d.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne (sub_ne_zero.mpr hne))
    let i : Fin 5 := ⟨d.val - 1, by omega⟩
    refine ⟨i, SnubHexagonalVertex.ext ?_⟩
    rw [snubHexagonalNeighbor_apply_coe, hn]; congr 2
    rw [show (⟨i.val + 1, by omega⟩ : Fin 6) = d from Fin.ext (by dsimp [i]; omega)]
    exact (add_sub_cancel _ _).symm
  · subst hi; rw [snubHexagonalGrid_adj, snubHexagonalNeighbor_apply_coe]
    exact triangularLatticeGraph_adj_add_triangularStep v.coords _

/-- Explicit equivalence `Fin 5 ≃ snubHexagonalGrid.neighborSet v` induced by
`PaperLib.SimpleGraph.snubHexagonalNeighbor`. -/
@[expose] def snubHexagonalNeighborEquiv (v : SnubHexagonalVertex) :
    Fin 5 ≃ snubHexagonalGrid.neighborSet v where
  toFun i := ⟨snubHexagonalNeighbor v i, adj_snubHexagonal_iff_exists_neighbor.mpr ⟨i, rfl⟩⟩
  invFun w :=
    ⟨(triangularStepIndex (w.val.coords - v.coords) - snubHexagonalCenterIndex v).val - 1, by omega⟩
  left_inv i := by
    apply Fin.ext; dsimp only [snubHexagonalNeighbor_apply_coe]
    rw [add_sub_cancel_left, triangularStepIndex_triangularStep, add_sub_cancel_left]
    change (i.val + 1) - 1 = i.val; omega
  right_inv w := by
    rcases w with ⟨w_val, hw⟩; obtain ⟨i, rfl⟩ := adj_snubHexagonal_iff_exists_neighbor.mp hw
    apply Subtype.ext; dsimp only; congr 1; apply Fin.ext
    dsimp only [snubHexagonalNeighbor_apply_coe]
    rw [add_sub_cancel_left, triangularStepIndex_triangularStep, add_sub_cancel_left]
    change (i.val + 1) - 1 = i.val; omega
/-- Local finiteness of `PaperLib.SimpleGraph.snubHexagonalGrid`, witnessed by
`snubHexagonalNeighborEquiv`. -/
instance instLocallyFiniteSnubHexagonalGrid : snubHexagonalGrid.LocallyFinite :=
  fun v ↦ Fintype.ofEquiv (Fin 5) (snubHexagonalNeighborEquiv v)
/-- Every vertex of `PaperLib.SimpleGraph.snubHexagonalGrid` has degree `5`. -/
@[simp]
theorem snubHexagonalGrid_degree (v : SnubHexagonalVertex) : snubHexagonalGrid.degree v = 5 := by
  rw [← card_neighborSet_eq_degree]
  exact (Fintype.card_congr (snubHexagonalNeighborEquiv v)).symm.trans (Fintype.card_fin 5)
/-- The snub hexagonal grid `PaperLib.SimpleGraph.snubHexagonalGrid` is $5$-regular. -/
theorem isRegularOfDegree_snubHexagonalGrid : snubHexagonalGrid.IsRegularOfDegree 5 :=
  snubHexagonalGrid_degree

/-- Property (F1) of `PaperLib.SimpleGraph.snubHexagonalGrid`: `snubHexagonalNeighbor v i` and
`snubHexagonalNeighbor v j` are adjacent iff `i.1 + 1 = j.1 ∨ j.1 + 1 = i.1`. -/
theorem adj_snubHexagonalNeighbor_iff (v : SnubHexagonalVertex) (i j : Fin 5) :
    snubHexagonalGrid.Adj (snubHexagonalNeighbor v i) (snubHexagonalNeighbor v j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  rw [snubHexagonalGrid_adj, triangularLatticeGraph_adj, triangularDist_def,
    snubHexagonalNeighbor_apply_coe, snubHexagonalNeighbor_apply_coe, add_sub_add_left_eq_sub,
    triangularNorm_sub_triangularStep_eq_one_iff, add_sub_add_left_eq_sub,
    add_sub_add_left_eq_sub]
  fin_cases i <;> fin_cases j <;> decide

private lemma snubHexagonalCenterIndex_neighbor_eq (v : SnubHexagonalVertex) :
    snubHexagonalCenterIndex (snubHexagonalNeighbor v 0) = snubHexagonalCenterIndex v + 5 ∧
      snubHexagonalCenterIndex (snubHexagonalNeighbor v 1) = snubHexagonalCenterIndex v + 2 ∧
      snubHexagonalCenterIndex (snubHexagonalNeighbor v 2) = snubHexagonalCenterIndex v + 4 ∧
      snubHexagonalCenterIndex (snubHexagonalNeighbor v 3) = snubHexagonalCenterIndex v + 3 ∧
      snubHexagonalCenterIndex (snubHexagonalNeighbor v 4) = snubHexagonalCenterIndex v + 1 := by
  have hm0 := snubHexagonalCenterIndex_spec v
  obtain ⟨m, hm⟩ : ∃ m : Fin 6, snubHexagonalCenterIndex v = m := ⟨_, rfl⟩
  rw [hm] at hm0 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (symm; rw [← snubHexagonalCenterIndex_eq_iff,
    snubHexagonalNeighbor_apply_coe, hm]; fin_cases m <;> simp [triangularStep] at hm0 ⊢ <;> omega)

/-- Property (F2) of `PaperLib.SimpleGraph.snubHexagonalGrid`: incident hexagon centers of
`v₀..v₄` and their pairwise squared Euclidean distance `7`. -/
theorem snubHexagonalCenter_neighbors (v : SnubHexagonalVertex) :
    snubHexagonalCenter (snubHexagonalNeighbor v 0) = snubHexagonalCenter v ∧
      snubHexagonalCenter (snubHexagonalNeighbor v 4) = snubHexagonalCenter v ∧
      snubHexagonalCenter (snubHexagonalNeighbor v 2) =
        snubHexagonalCenter (snubHexagonalNeighbor v 3) ∧
      snubHexagonalCenter (snubHexagonalNeighbor v 1) =
        v.coords + 2 • triangularStep (snubHexagonalCenterIndex v + 2) ∧
      _root_.Complex.normSq (triangularLatticeEmbed (snubHexagonalCenter v) -
        triangularLatticeEmbed (snubHexagonalCenter (snubHexagonalNeighbor v 2))) = 7 ∧
      _root_.Complex.normSq (triangularLatticeEmbed (snubHexagonalCenter v) -
        triangularLatticeEmbed (snubHexagonalCenter (snubHexagonalNeighbor v 1))) = 7 ∧
      _root_.Complex.normSq (triangularLatticeEmbed
          (snubHexagonalCenter (snubHexagonalNeighbor v 2)) -
        triangularLatticeEmbed (snubHexagonalCenter (snubHexagonalNeighbor v 1))) = 7 := by
  rcases snubHexagonalCenterIndex_neighbor_eq v with ⟨hc0, hc1, hc2, hc3, hc4⟩
  simp only [snubHexagonalCenter_def, snubHexagonalNeighbor_apply_coe, hc0, hc1, hc2, hc3, hc4,
    ← triangularLatticeEmbed_sub, normSq_triangularLatticeEmbed]
  obtain ⟨m, hm⟩ : ∃ m : Fin 6, snubHexagonalCenterIndex v = m := ⟨_, rfl⟩; rw [hm]
  refine ⟨by fin_cases m <;> ext <;> simp [triangularStep],
    by fin_cases m <;> ext <;> simp [triangularStep], add_right_comm v.coords _ _,
    (add_assoc _ _ _).trans (congrArg (v.coords + ·) (two_nsmul _).symm),
    by fin_cases m <;> dsimp [triangularStep] <;> push_cast <;> ring_nf,
    by fin_cases m <;> dsimp [triangularStep] <;> push_cast <;> ring_nf,
    by fin_cases m <;> dsimp [triangularStep] <;> push_cast <;> ring_nf⟩

/-- Property (F3) of `PaperLib.SimpleGraph.snubHexagonalGrid`: `v` is the 5th (`4`), 3rd (`2`),
2nd (`1`), 4th (`3`), and 1st (`0`) counterclockwise neighbor of `snubHexagonalNeighbor v 0..4`. -/
theorem snubHexagonalNeighbor_return (v : SnubHexagonalVertex) :
    snubHexagonalNeighbor (snubHexagonalNeighbor v 0) 4 = v ∧
      snubHexagonalNeighbor (snubHexagonalNeighbor v 1) 2 = v ∧
      snubHexagonalNeighbor (snubHexagonalNeighbor v 2) 1 = v ∧
      snubHexagonalNeighbor (snubHexagonalNeighbor v 3) 3 = v ∧
      snubHexagonalNeighbor (snubHexagonalNeighbor v 4) 0 = v := by
  rcases snubHexagonalCenterIndex_neighbor_eq v with ⟨hc0, hc1, hc2, hc3, hc4⟩
  obtain ⟨m, hm⟩ : ∃ m : Fin 6, snubHexagonalCenterIndex v = m := ⟨_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply SnubHexagonalVertex.ext;
      simp only [snubHexagonalNeighbor_apply_coe, hc0, hc1, hc2, hc3, hc4, hm];
      fin_cases m <;> ext <;> simp [triangularStep])
@[simp, grind =] theorem snubHexagonalNeighbor_zero_four (v : SnubHexagonalVertex) :
    snubHexagonalNeighbor (snubHexagonalNeighbor v 0) 4 = v := (snubHexagonalNeighbor_return v).1
@[simp, grind =] theorem snubHexagonalNeighbor_one_two (v : SnubHexagonalVertex) :
    snubHexagonalNeighbor (snubHexagonalNeighbor v 1) 2 = v := (snubHexagonalNeighbor_return v).2.1
@[simp, grind =] theorem snubHexagonalNeighbor_two_one (v : SnubHexagonalVertex) :
    snubHexagonalNeighbor (snubHexagonalNeighbor v 2) 1 = v :=
  (snubHexagonalNeighbor_return v).2.2.1
@[simp, grind =] theorem snubHexagonalNeighbor_three_three (v : SnubHexagonalVertex) :
    snubHexagonalNeighbor (snubHexagonalNeighbor v 3) 3 = v :=
  (snubHexagonalNeighbor_return v).2.2.2.1
@[simp, grind =] theorem snubHexagonalNeighbor_four_zero (v : SnubHexagonalVertex) :
    snubHexagonalNeighbor (snubHexagonalNeighbor v 4) 0 = v :=
  (snubHexagonalNeighbor_return v).2.2.2.2

/-- Sublattice shift `p ↦ p + (d.1, 7 * d.2 - 2 * d.1)` on
`PaperLib.SimpleGraph.snubHexagonalGrid`. -/
@[expose] def snubHexagonalShiftIso (d : ℤ × ℤ) : snubHexagonalGrid ≃g snubHexagonalGrid where
  toFun v := ⟨v.coords + (d.1, 7 * d.2 - 2 * d.1), by have := v.mod_ne; dsimp; omega⟩
  invFun v := ⟨v.coords - (d.1, 7 * d.2 - 2 * d.1), by have := v.mod_ne; dsimp; omega⟩
  left_inv v := SnubHexagonalVertex.ext (add_sub_cancel_right v.coords _)
  right_inv v := SnubHexagonalVertex.ext (sub_add_cancel v.coords _)
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk, snubHexagonalGrid_adj, triangularLatticeGraph_adj,
      triangularDist_add_right, implies_true]
@[simp, grind =]
theorem snubHexagonalShiftIso_apply_coe (d : ℤ × ℤ) (v : SnubHexagonalVertex) :
    (snubHexagonalShiftIso d v).coords = v.coords + (d.1, 7 * d.2 - 2 * d.1) := rfl
private lemma snubHexagonalShiftIso_preserves_neighbor (d : ℤ × ℤ) (w : SnubHexagonalVertex)
    (i : Fin 5) :
    snubHexagonalShiftIso d (snubHexagonalNeighbor w i) =
      snubHexagonalNeighbor (snubHexagonalShiftIso d w) i := by
  have hc : snubHexagonalCenterIndex (snubHexagonalShiftIso d w) = snubHexagonalCenterIndex w := by
    symm; rw [← snubHexagonalCenterIndex_eq_iff, snubHexagonalShiftIso_apply_coe]
    have hm := snubHexagonalCenterIndex_spec w
    simp only [Prod.fst_add, Prod.snd_add] at hm ⊢; omega
  apply SnubHexagonalVertex.ext
  simp only [snubHexagonalShiftIso_apply_coe, snubHexagonalNeighbor_apply_coe, hc]
  exact Prod.ext (by simp; ring) (by simp; ring)

/-- Counterclockwise $60^\circ$ rotation `triangularLatticeRot60` restricted to an automorphism of
`PaperLib.SimpleGraph.snubHexagonalGrid`. -/
@[expose] def snubHexagonalRot60Iso : snubHexagonalGrid ≃g snubHexagonalGrid where
  toFun v := ⟨triangularLatticeRot60 v.coords, by
    have := v.mod_ne; dsimp only [triangularLatticeRot60_def]; omega⟩
  invFun v := ⟨(v.coords.2, v.coords.2 - v.coords.1), by have := v.mod_ne; omega⟩
  left_inv v := SnubHexagonalVertex.ext (by ext <;> simp [triangularLatticeRot60_def])
  right_inv v := SnubHexagonalVertex.ext (by ext <;> simp [triangularLatticeRot60_def])
  map_rel_iff' {u v} := by
    change triangularDist (triangularLatticeRot60 u.coords) (triangularLatticeRot60 v.coords) = 1 ↔
      triangularDist u.coords v.coords = 1
    rw [triangularDist_def, triangularDist_def, ← triangularLatticeRot60_sub,
      triangularNorm_triangularLatticeRot60]
@[simp, grind =]
theorem snubHexagonalRot60Iso_apply_coe (v : SnubHexagonalVertex) :
    (snubHexagonalRot60Iso v).coords = triangularLatticeRot60 v.coords := rfl
private lemma snubHexagonalCenterIndex_rot60 (w : SnubHexagonalVertex) :
    snubHexagonalCenterIndex (snubHexagonalRot60Iso w) = snubHexagonalCenterIndex w + 1 := by
  symm; rw [← snubHexagonalCenterIndex_eq_iff, snubHexagonalRot60Iso_apply_coe,
    ← triangularLatticeRot60_triangularStep, ← triangularLatticeRot60_add]
  have := snubHexagonalCenterIndex_spec w; simp only [triangularLatticeRot60_def]; omega
private lemma snubHexagonalRot60Iso_preserves_neighbor (w : SnubHexagonalVertex) (i : Fin 5) :
    snubHexagonalRot60Iso (snubHexagonalNeighbor w i) =
      snubHexagonalNeighbor (snubHexagonalRot60Iso w) i := by
  apply SnubHexagonalVertex.ext
  rw [snubHexagonalRot60Iso_apply_coe, snubHexagonalNeighbor_apply_coe,
    triangularLatticeRot60_add, triangularLatticeRot60_triangularStep,
    snubHexagonalNeighbor_apply_coe, snubHexagonalRot60Iso_apply_coe,
    snubHexagonalCenterIndex_rot60, add_right_comm]

private def snubHexagonalRotPow : ℕ → snubHexagonalGrid ≃g snubHexagonalGrid
  | 0 => Iso.refl | n + 1 => (snubHexagonalRotPow n).trans snubHexagonalRot60Iso
private lemma snubHexagonalRotPow_preserves_neighbor (n : ℕ) (w : SnubHexagonalVertex) (i : Fin 5) :
    snubHexagonalRotPow n (snubHexagonalNeighbor w i) =
      snubHexagonalNeighbor (snubHexagonalRotPow n w) i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change snubHexagonalRot60Iso (snubHexagonalRotPow n _) =
      snubHexagonalNeighbor (snubHexagonalRot60Iso _) i
    rw [ih, snubHexagonalRot60Iso_preserves_neighbor]; rfl
private lemma snubHexagonalCenterIndex_rotPow (n : ℕ) (w : SnubHexagonalVertex) :
    snubHexagonalCenterIndex (snubHexagonalRotPow n w) =
      snubHexagonalCenterIndex w + ⟨n % 6, Nat.mod_lt n (by decide)⟩ := by
  induction n with
  | zero => change snubHexagonalCenterIndex w = snubHexagonalCenterIndex w + 0; simp
  | succ n ih =>
    change snubHexagonalCenterIndex (snubHexagonalRot60Iso (snubHexagonalRotPow n w)) = _
    rw [snubHexagonalCenterIndex_rot60, ih, add_assoc]; congr 1; apply Fin.ext; simp [Fin.add_def]

/-- Orientation-preserving transitive automorphisms of `PaperLib.SimpleGraph.snubHexagonalGrid`
preserving all five counterclockwise neighbor indices everywhere. -/
theorem exists_snubHexagonalAut_preserving_neighbor (u v : SnubHexagonalVertex) :
    ∃ e : snubHexagonalGrid ≃g snubHexagonalGrid, e u = v ∧
        ∀ w (i : Fin 5), e (snubHexagonalNeighbor w i) = snubHexagonalNeighbor (e w) i := by
  let k : Fin 6 := snubHexagonalCenterIndex v - snubHexagonalCenterIndex u
  let u' : SnubHexagonalVertex := snubHexagonalRotPow k.val u
  have hcenter : snubHexagonalCenterIndex u' = snubHexagonalCenterIndex v := by
    dsimp only [u']; rw [snubHexagonalCenterIndex_rotPow,
      show (⟨k.val % 6, Nat.mod_lt k.val (by decide)⟩ : Fin 6) =
          k from Fin.ext (Nat.mod_eq_of_lt k.isLt)]
    exact add_sub_cancel _ _
  have hdiff_mod : (2 * (v.coords.1 - u'.coords.1) + (v.coords.2 - u'.coords.2)) % 7 = 0 := by
    have hu' := snubHexagonalCenterIndex_spec u'; have hv := snubHexagonalCenterIndex_spec v
    rw [hcenter] at hu'; simp only [Prod.fst_add, Prod.snd_add] at hu' hv; omega
  let d : ℤ × ℤ :=
    (v.coords.1 - u'.coords.1, (2 * (v.coords.1 - u'.coords.1) + (v.coords.2 - u'.coords.2)) / 7)
  have hshift : snubHexagonalShiftIso d u' = v :=
    SnubHexagonalVertex.ext (Prod.ext (by simp [d]) (by simp [d]; omega))
  refine ⟨(snubHexagonalRotPow k.val).trans (snubHexagonalShiftIso d), hshift, fun w i ↦ ?_⟩
  change snubHexagonalShiftIso d (snubHexagonalRotPow k.val (snubHexagonalNeighbor w i)) =
    snubHexagonalNeighbor (snubHexagonalShiftIso d (snubHexagonalRotPow k.val w)) i
  rw [snubHexagonalRotPow_preserves_neighbor, snubHexagonalShiftIso_preserves_neighbor]

/-- The snub hexagonal grid `PaperLib.SimpleGraph.snubHexagonalGrid` is vertex-transitive. -/
theorem isVertexTransitive_snubHexagonalGrid : snubHexagonalGrid.IsVertexTransitive := by
  rw [isVertexTransitive_iff]; intro u v
  obtain ⟨e, he, _⟩ := exists_snubHexagonalAut_preserving_neighbor u v; exact ⟨e, he⟩

private lemma snubHexagonal_reachable_around_center {h : ℤ × ℤ} (hh : (2 * h.1 + h.2) % 7 = 0)
    {u w : SnubHexagonalVertex} (hu : triangularLatticeGraph.Adj h u.coords)
    (hw : triangularLatticeGraph.Adj h w.coords) : snubHexagonalGrid.Reachable u w := by
  let ringPt : Fin 6 → SnubHexagonalVertex := fun m ↦
    ⟨h + triangularStep m, by fin_cases m <;> simp [triangularStep] <;> omega⟩
  have hstep : ∀ m : Fin 6, snubHexagonalGrid.Adj (ringPt m) (ringPt (m + 1)) := fun m ↦ by
    rw [snubHexagonalGrid_adj, triangularLatticeGraph_adj, triangularDist_def]
    change triangularNorm ((h + triangularStep m) - (h + triangularStep (m + 1))) = 1
    rw [add_sub_add_left_eq_sub, triangularNorm_sub_triangularStep_eq_one_iff]; right; abel
  have hreach0 : ∀ m : Fin 6, snubHexagonalGrid.Reachable (ringPt 0) (ringPt m) := by
    rintro ⟨k, hk⟩; induction k with
    | zero => exact Reachable.refl _
    | succ k ih => exact (ih (by omega)).trans ((show (⟨k, by omega⟩ : Fin 6) + 1 =
        (⟨k + 1, hk⟩ : Fin 6) from Fin.ext (Nat.mod_eq_of_lt hk)) ▸ (hstep ⟨k, by omega⟩).reachable)
  obtain ⟨m₁, hm₁⟩ := triangularLatticeGraph_adj_iff_exists_triangularStep.mp hu
  obtain ⟨m₂, hm₂⟩ := triangularLatticeGraph_adj_iff_exists_triangularStep.mp hw
  rw [show u = ringPt m₁ from SnubHexagonalVertex.ext hm₁,
    show w = ringPt m₂ from SnubHexagonalVertex.ext hm₂]; exact (hreach0 m₁).symm.trans (hreach0 m₂)
private lemma snubHexagonal_reachable_of_walk :
    ∀ (n : ℕ) (a b : ℤ × ℤ) (ha : (2 * a.1 + a.2) % 7 ≠ 0) (hb : (2 * b.1 + b.2) % 7 ≠ 0)
      (p : triangularLatticeGraph.Walk a b),
      p.length ≤ n → snubHexagonalGrid.Reachable ⟨a, ha⟩ ⟨b, hb⟩
  | 0, _, _, _, _, Walk.nil, _ | _ + 1, _, _, _, _, Walk.nil, _ => Reachable.refl _
  | 0, _, _, _, _, Walk.cons _ _, hn => by simp at hn
  | n + 1, a, b, ha, hb, @Walk.cons _ _ _ m _ ham rest, hn => by
    by_cases hm : (2 * m.1 + m.2) % 7 = 0
    · cases rest with
      | nil => exact False.elim (hb hm)
      | @cons _ c _ hmc rest' =>
        have hc : (2 * c.1 + c.2) % 7 ≠ 0 := by
          obtain ⟨s, rfl⟩ := triangularLatticeGraph_adj_iff_exists_triangularStep.mp hmc
          fin_cases s <;> simp [triangularStep] <;> omega
        exact (snubHexagonal_reachable_around_center hm ham.symm hmc).trans
          (snubHexagonal_reachable_of_walk n c b hc hb rest'
            (by simp only [Walk.length_cons] at hn; omega))
    · exact (show snubHexagonalGrid.Adj ⟨a, ha⟩ ⟨m, hm⟩ from ham).reachable.trans
        (snubHexagonal_reachable_of_walk n m b hm hb rest
          (by simp only [Walk.length_cons] at hn; omega))

/-- The snub hexagonal grid `PaperLib.SimpleGraph.snubHexagonalGrid` is connected. -/
theorem connected_snubHexagonalGrid : snubHexagonalGrid.Connected := ⟨fun u v ↦
  let ⟨p⟩ := connected_triangularLatticeGraph.preconnected u.coords v.coords
  snubHexagonal_reachable_of_walk p.length u.coords v.coords u.mod_ne v.mod_ne p le_rfl⟩

/-- The snub hexagonal grid `PaperLib.SimpleGraph.snubHexagonalGrid` is twin-free. -/
theorem isClosedTwinFree_snubHexagonalGrid : snubHexagonalGrid.IsClosedTwinFree := by
  refine isClosedTwinFree_of_exists_adj_not_adj fun u v huv ↦ ?_
  obtain ⟨i, rfl⟩ := adj_snubHexagonal_iff_exists_neighbor.mp huv
  let j : Fin 5 := if i.val ≤ 2 then 4 else 0
  refine ⟨snubHexagonalNeighbor u j, adj_snubHexagonal_iff_exists_neighbor.mpr ⟨j, rfl⟩,
    (snubHexagonalNeighbor_injective u).ne (by fin_cases i <;> decide), ?_⟩
  rw [adj_snubHexagonalNeighbor_iff]; fin_cases i <;> decide

/-- Periodic model equivalence `((ℤ × ℤ) × Fin 6) ≃ SnubHexagonalVertex` sending
`((a, b), k) ↦ ⟨(a, 7 * b - 2 * a + (k.1 + 1)), _⟩`. -/
@[expose] def snubHexagonalPeriodicEquiv : ((ℤ × ℤ) × Fin 6) ≃ SnubHexagonalVertex where
  toFun x := ⟨(x.1.1, 7 * x.1.2 - 2 * x.1.1 + ((x.2.val : ℤ) + 1)), by
    have := x.2.isLt; dsimp; omega⟩
  invFun v := ((v.coords.1, (2 * v.coords.1 + v.coords.2) / 7),
    ⟨((2 * v.coords.1 + v.coords.2) % 7 - 1).toNat, by have := v.mod_ne; omega⟩)
  left_inv x := by
    rcases x with ⟨⟨a, b⟩, k⟩; have := k.isLt
    exact Prod.ext (Prod.ext rfl (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv v := by have := v.mod_ne; exact SnubHexagonalVertex.ext (Prod.ext rfl (by dsimp; omega))
@[simp, grind =]
theorem snubHexagonalPeriodicEquiv_apply_coe (x : (ℤ × ℤ) × Fin 6) :
    (snubHexagonalPeriodicEquiv x).coords =
      (x.1.1, 7 * x.1.2 - 2 * x.1.1 + ((x.2.val : ℤ) + 1)) := rfl
/-- Shifting `(a, b)` by `d` in `snubHexagonalPeriodicEquiv` corresponds to
`snubHexagonalShiftIso d`. -/
@[simp]
theorem snubHexagonalPeriodicEquiv_add (p d : ℤ × ℤ) (k : Fin 6) :
    snubHexagonalPeriodicEquiv (p + d, k) =
      snubHexagonalShiftIso d (snubHexagonalPeriodicEquiv (p, k)) :=
  SnubHexagonalVertex.ext (Prod.ext rfl (by simp; ring))

end SnubHexagonalGrid

end SimpleGraph

end PaperLib
