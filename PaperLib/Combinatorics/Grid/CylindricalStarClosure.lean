module

public import PaperLib.Combinatorics.GrundyDomination.StarForcing
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Sharp Star-Closure Bounds on Cylindrical Grids

Sharp upper bounds for the star (skew zero) forcing closure of monochromatic subsets in
cylindrical grid graphs `pathGraph n □ cycleGraph (2 * m)` (`2 ≤ n ≤ m`), together with a tight
column-projection witness and counterexample on `pathGraph 3 □ cycleGraph 6`.

## Main declarations

- **Bipartition, symmetry, and minimum degree**: `SimpleGraph.cylinderEvenPart`,
  `SimpleGraph.cylinderOddPart`, `SimpleGraph.disjoint_cylinderEvenPart_cylinderOddPart`,
  `SimpleGraph.cylinderEvenPart_union_cylinderOddPart`,
  `SimpleGraph.isBipartiteWith_boxProd_pathGraph_cycleGraph`, `SimpleGraph.cylinderShiftIso`,
  `SimpleGraph.cylinderShiftIso_image_cylinderEvenPart`,
  `SimpleGraph.cylinderShiftIso_image_cylinderOddPart`,
  `SimpleGraph.three_le_degree_boxProd_pathGraph_cycleGraph`,
  `SimpleGraph.two_le_degree_boxProd_pathGraph_cycleGraph`, and
  `SimpleGraph.starClosure_empty_boxProd_pathGraph_cycleGraph`.
- **Sharp cylindrical star-closure bounds**:
  `SimpleGraph.starClosure_boxProd_pathGraph_cycleGraph_ncard_le`,
  `SimpleGraph.starClosure_boxProd_pathGraph_cycleGraph_ncard_le_mul`,
  `SimpleGraph.starClosure_boxProd_pathGraph_cycleGraph_rows_le`, and
  `SimpleGraph.starClosure_boxProd_pathGraph_cycleGraph_cols_le`.
- **Witnesses on `P₃ □ C₆`**: `SimpleGraph.starClosure_pathGraph_three_cycleGraph_six_eq`,
  `SimpleGraph.snd_image_starClosure_pathGraph_three_cycleGraph_six`,
  `SimpleGraph.starClosure_pathGraph_three_cycleGraph_six_ncard`, and
  `SimpleGraph.not_cols_card_le_of_starClosure_pathGraph_three_cycleGraph_six`.

## References

* Beth Bjorkman, Sean English, Johnathan Koch, *Cost-Benefit Analysis for PMU Placement in Power
  Grids*, arXiv:2601.19775 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Bipartition, Shift Isomorphism, and Minimum Degree -/

section BipartitionAndDegree

/-- The even parity bipartition class of the cylindrical grid `pathGraph n □ cycleGraph (2 * m)`,
consisting of vertices `(r, c)` with `(r.val + c.val) % 2 = 0`. -/
def cylinderEvenPart (n m : ℕ) : Set (Fin n × Fin (2 * m)) :=
  {p | (p.1.val + p.2.val) % 2 = 0}

/-- Definitional unfolding of `SimpleGraph.cylinderEvenPart`. -/
lemma cylinderEvenPart_def (n m : ℕ) :
    cylinderEvenPart n m = {p : Fin n × Fin (2 * m) | (p.1.val + p.2.val) % 2 = 0} := by rfl

/-- Membership characterization for `SimpleGraph.cylinderEvenPart`. -/
@[simp, grind =]
lemma mem_cylinderEvenPart (n m : ℕ) (p : Fin n × Fin (2 * m)) :
    p ∈ cylinderEvenPart n m ↔ (p.1.val + p.2.val) % 2 = 0 := Iff.rfl

/-- The odd parity bipartition class of the cylindrical grid `pathGraph n □ cycleGraph (2 * m)`,
consisting of vertices `(r, c)` with `(r.val + c.val) % 2 = 1`. -/
def cylinderOddPart (n m : ℕ) : Set (Fin n × Fin (2 * m)) :=
  {p | (p.1.val + p.2.val) % 2 = 1}

/-- Definitional unfolding of `SimpleGraph.cylinderOddPart`. -/
lemma cylinderOddPart_def (n m : ℕ) :
    cylinderOddPart n m = {p : Fin n × Fin (2 * m) | (p.1.val + p.2.val) % 2 = 1} := by rfl

/-- Membership characterization for `SimpleGraph.cylinderOddPart`. -/
@[simp, grind =]
lemma mem_cylinderOddPart (n m : ℕ) (p : Fin n × Fin (2 * m)) :
    p ∈ cylinderOddPart n m ↔ (p.1.val + p.2.val) % 2 = 1 := Iff.rfl

/-- `SimpleGraph.cylinderEvenPart n m` and `SimpleGraph.cylinderOddPart n m` are disjoint. -/
lemma disjoint_cylinderEvenPart_cylinderOddPart (n m : ℕ) :
    Disjoint (cylinderEvenPart n m) (cylinderOddPart n m) :=
  Set.disjoint_left.mpr fun p h0 h1 ↦ by
    rw [mem_cylinderEvenPart] at h0
    rw [mem_cylinderOddPart] at h1
    omega

/-- `SimpleGraph.cylinderEvenPart n m` and `SimpleGraph.cylinderOddPart n m` cover all vertices. -/
lemma cylinderEvenPart_union_cylinderOddPart (n m : ℕ) :
    cylinderEvenPart n m ∪ cylinderOddPart n m = Set.univ := by
  ext p
  simp only [Set.mem_union, mem_cylinderEvenPart, mem_cylinderOddPart, Set.mem_univ, iff_true]
  omega

/-- The cylindrical grid `pathGraph n □ cycleGraph (2 * m)` is bipartite with parts
`cylinderEvenPart n m` and `cylinderOddPart n m`. -/
theorem isBipartiteWith_boxProd_pathGraph_cycleGraph (n m : ℕ) :
    (pathGraph n □ cycleGraph (2 * m)).IsBipartiteWith
      (cylinderEvenPart n m) (cylinderOddPart n m) where
  disjoint := disjoint_cylinderEvenPart_cylinderOddPart n m
  mem_of_adj {u v} hadj := by
    rw [boxProd_adj] at hadj
    simp only [mem_cylinderEvenPart, mem_cylinderOddPart]
    rcases hadj with ⟨hpath, hcol⟩ | ⟨hcyc, hrow⟩
    · rw [pathGraph_adj] at hpath
      have hcol' : u.2.val = v.2.val := congrArg Fin.val hcol
      omega
    · have : NeZero (2 * m) := u.2.neZero
      have hmpos : 0 < 2 * m := Nat.pos_of_ne_zero (NeZero.ne (2 * m))
      have hm2 : 2 ≤ 2 * m := by omega
      have hrow' : u.1.val = v.1.val := congrArg Fin.val hrow
      have h1 : (1 : Fin (2 * m)).val = 1 := Fin.val_one_of_two_le hm2
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcyc with h | h
      · have hv : v.2.val = (u.2.val + 1) % (2 * m) := by simp [h, Fin.val_add]
        have hmod : v.2.val % 2 = (u.2.val + 1) % 2 := by
          rw [hv, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)]
        omega
      · have hu : u.2.val = (v.2.val + 1) % (2 * m) := by simp [h, Fin.val_add]
        have hmod : u.2.val % 2 = (v.2.val + 1) % 2 := by
          rw [hu, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)]
        omega

/-- Rotational graph automorphism `(r, c) ↦ (r, c + 1)` on `pathGraph n □ cycleGraph (2 * m)`. -/
def cylinderShiftIso (n m : ℕ) :
    (pathGraph n □ cycleGraph (2 * m)) ≃g (pathGraph n □ cycleGraph (2 * m)) where
  toFun p := let : NeZero (2 * m) := p.2.neZero; (p.1, p.2 + 1)
  invFun p := let : NeZero (2 * m) := p.2.neZero; (p.1, p.2 - 1)
  left_inv p := by let : NeZero (2 * m) := p.2.neZero; ext <;> simp
  right_inv p := by let : NeZero (2 * m) := p.2.neZero; ext <;> simp
  map_rel_iff' {p q} := by
    let : NeZero (2 * m) := p.2.neZero
    simp only [Equiv.coe_fn_mk, boxProd_adj, cycleGraph_adj', add_left_inj,
      add_sub_add_right_eq_sub]

/-- Formula for applying `SimpleGraph.cylinderShiftIso`. -/
@[simp]
lemma cylinderShiftIso_apply (n m : ℕ) [NeZero (2 * m)] (p : Fin n × Fin (2 * m)) :
    cylinderShiftIso n m p = (p.1, p.2 + 1) := by rfl

/-- Formula for applying the inverse of `SimpleGraph.cylinderShiftIso`. -/
@[simp]
lemma cylinderShiftIso_symm_apply (n m : ℕ) [NeZero (2 * m)] (p : Fin n × Fin (2 * m)) :
    (cylinderShiftIso n m).symm p = (p.1, p.2 - 1) := by rfl

private lemma cylinderShiftIso_mem_iff_even_odd (n m : ℕ) (p : Fin n × Fin (2 * m)) :
    cylinderShiftIso n m p ∈ cylinderOddPart n m ↔ p ∈ cylinderEvenPart n m := by
  let : NeZero (2 * m) := p.2.neZero
  have hmpos : 0 < 2 * m := Nat.pos_of_ne_zero (NeZero.ne (2 * m))
  have hm2 : 2 ≤ 2 * m := by omega
  have h1 : (1 : Fin (2 * m)).val = 1 := Fin.val_one_of_two_le hm2
  simp only [cylinderShiftIso_apply, mem_cylinderOddPart, mem_cylinderEvenPart, Fin.val_add, h1]
  have hmod : (p.2.val + 1) % (2 * m) % 2 = (p.2.val + 1) % 2 :=
    Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)
  omega

/-- `SimpleGraph.cylinderShiftIso` maps `cylinderEvenPart n m` onto `cylinderOddPart n m`. -/
lemma cylinderShiftIso_image_cylinderEvenPart (n m : ℕ) :
    cylinderShiftIso n m '' cylinderEvenPart n m = cylinderOddPart n m := by
  ext q
  obtain ⟨p, rfl⟩ := (cylinderShiftIso n m).surjective q
  rw [(cylinderShiftIso n m).injective.mem_set_image]
  exact (cylinderShiftIso_mem_iff_even_odd n m p).symm

/-- `SimpleGraph.cylinderShiftIso` maps `cylinderOddPart n m` onto `cylinderEvenPart n m`. -/
lemma cylinderShiftIso_image_cylinderOddPart (n m : ℕ) :
    cylinderShiftIso n m '' cylinderOddPart n m = cylinderEvenPart n m := by
  ext q
  obtain ⟨p, rfl⟩ := (cylinderShiftIso n m).surjective q
  rw [(cylinderShiftIso n m).injective.mem_set_image]
  have h := cylinderShiftIso_mem_iff_even_odd n m p
  simp only [mem_cylinderOddPart, mem_cylinderEvenPart] at h ⊢
  omega

/-- Every vertex of `pathGraph n □ cycleGraph (2 * m)` has degree at least `3` when `2 ≤ n` and
`2 ≤ m`. -/
theorem three_le_degree_boxProd_pathGraph_cycleGraph {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (p : Fin n × Fin (2 * m)) : 3 ≤ (pathGraph n □ cycleGraph (2 * m)).degree p := by
  rw [degree_boxProd]
  have hpath : 1 ≤ (pathGraph n).degree p.1 := by
    rw [← card_neighborFinset_eq_degree, Finset.one_le_card]
    by_cases hp : p.1.val = 0
    · refine ⟨⟨1, by omega⟩, (mem_neighborFinset _ _ _).mpr ?_⟩
      rw [pathGraph_adj]; left; simp [hp]
    · refine ⟨⟨p.1.val - 1, by omega⟩, (mem_neighborFinset _ _ _).mpr ?_⟩
      rw [pathGraph_adj]; right; simp only; omega
  have hcyc_aux : ∀ {N : ℕ}, 3 ≤ N → ∀ x : Fin N, (cycleGraph N).degree x = 2 := by
    intro N hN x
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
    exact cycleGraph_degree_three_le
  have hcyc : (cycleGraph (2 * m)).degree p.2 = 2 := hcyc_aux (by omega) p.2
  omega

/-- Every vertex of `pathGraph n □ cycleGraph (2 * m)` has degree at least `2` when `2 ≤ n` and
`2 ≤ m`. -/
theorem two_le_degree_boxProd_pathGraph_cycleGraph {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (p : Fin n × Fin (2 * m)) : 2 ≤ (pathGraph n □ cycleGraph (2 * m)).degree p :=
  le_trans (by decide) (three_le_degree_boxProd_pathGraph_cycleGraph hn hm p)

/-- The star closure of `∅` in `pathGraph n □ cycleGraph (2 * m)` is empty when `2 ≤ n` and
`2 ≤ m`. -/
theorem starClosure_empty_boxProd_pathGraph_cycleGraph {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (pathGraph n □ cycleGraph (2 * m)).starClosure ∅ = ∅ :=
  starClosure_empty_of_two_le_degree fun u ↦
    exists_pair_ne_adj_of_two_le_degree (two_le_degree_boxProd_pathGraph_cycleGraph hn hm u)

end BipartitionAndDegree

/-! ### 2. Integer-Strip Lift, Strip Boxes, and Box Merging -/

section StripBoxMachinery

private def stripSet (n : ℕ) : Set (ℤ × ℤ) :=
  {p | 0 ≤ p.1 - p.2 ∧ p.1 - p.2 < (n : ℤ)}

private def projRow (n : ℕ) [NeZero n] (p : ℤ × ℤ) : Fin n :=
  ⟨((p.1 - p.2) % (n : ℤ)).toNat, by
    have hn : 0 < (n : ℤ) := Int.natCast_pos.mpr (NeZero.pos n)
    have h0 := Int.emod_nonneg (p.1 - p.2) (ne_of_gt hn)
    have h1 := Int.emod_lt_of_pos (p.1 - p.2) hn
    omega⟩

private def projCol (m : ℕ) [NeZero (2 * m)] (p : ℤ × ℤ) : Fin (2 * m) :=
  ⟨((p.1 + p.2) % ((2 * m : ℕ) : ℤ)).toNat, by
    have hm : 0 < ((2 * m : ℕ) : ℤ) := Int.natCast_pos.mpr (NeZero.pos (2 * m))
    have h0 := Int.emod_nonneg (p.1 + p.2) (ne_of_gt hm)
    have h1 := Int.emod_lt_of_pos (p.1 + p.2) hm
    omega⟩

private def proj (n m : ℕ) [NeZero n] [NeZero (2 * m)] (p : ℤ × ℤ) : Fin n × Fin (2 * m) :=
  (projRow n p, projCol m p)

private lemma proj_mem_cylinderEvenPart {n m : ℕ} [NeZero n] [NeZero (2 * m)]
    {p : ℤ × ℤ} (hp : p ∈ stripSet n) :
    proj n m p ∈ cylinderEvenPart n m := by
  simp only [stripSet, Set.mem_ofPred_eq] at hp
  rw [mem_cylinderEvenPart]
  change (((p.1 - p.2) % (n : ℤ)).toNat + ((p.1 + p.2) % ((2 * m : ℕ) : ℤ)).toNat) % 2 = 0
  have h1 : (((p.1 - p.2) % (n : ℤ)).toNat : ℤ) = p.1 - p.2 := by
    rw [Int.emod_eq_of_lt hp.1 hp.2, Int.toNat_of_nonneg hp.1]
  have h2 : (((p.1 + p.2) % ((2 * m : ℕ) : ℤ)).toNat : ℤ) =
      (p.1 + p.2) % ((2 * m : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (NeZero.ne (2 * m))))
  have h2m : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
  have hdiv := Int.mul_ediv_add_emod (p.1 + p.2) (2 * (m : ℤ))
  have hsum : (((p.1 - p.2) % (n : ℤ)).toNat : ℤ) +
      (((p.1 + p.2) % ((2 * m : ℕ) : ℤ)).toNat : ℤ) =
      2 * (p.1 - (m : ℤ) * ((p.1 + p.2) / (2 * (m : ℤ)))) := by
    rw [h1, h2, h2m]; linarith
  omega

private lemma proj_shift {n m : ℕ} [NeZero n] [NeZero (2 * m)] (k : ℤ) (p : ℤ × ℤ) :
    proj n m (p.1 + k * m, p.2 + k * m) = proj n m p := by
  apply Prod.ext <;> apply Fin.ext
  · change ((p.1 + k * m - (p.2 + k * m)) % (n : ℤ)).toNat = ((p.1 - p.2) % (n : ℤ)).toNat
    rw [show p.1 + k * m - (p.2 + k * m) = p.1 - p.2 by ring]
  · change ((p.1 + k * m + (p.2 + k * m)) % ((2 * m : ℕ) : ℤ)).toNat =
      ((p.1 + p.2) % ((2 * m : ℕ) : ℤ)).toNat
    rw [show p.1 + k * m + (p.2 + k * m) = (p.1 + p.2) + ((2 * m : ℕ) : ℤ) * k by
      push_cast; ring, Int.add_mul_emod_self_left]

private lemma proj_eq_proj_iff_of_mem_stripSet {n m : ℕ} [NeZero n] [NeZero (2 * m)]
    {p q : ℤ × ℤ} (hp : p ∈ stripSet n) (hq : q ∈ stripSet n) :
    proj n m p = proj n m q ↔ ∃ k : ℤ, p = (q.1 + k * m, q.2 + k * m) := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ proj_shift k q⟩
  have hrow : (projRow n p).val = (projRow n q).val := congrArg (fun x ↦ x.1.val) h
  have hcol : (projCol m p).val = (projCol m q).val := congrArg (fun x ↦ x.2.val) h
  change ((p.1 - p.2) % (n : ℤ)).toNat = ((q.1 - q.2) % (n : ℤ)).toNat at hrow
  change ((p.1 + p.2) % ((2 * m : ℕ) : ℤ)).toNat =
    ((q.1 + q.2) % ((2 * m : ℕ) : ℤ)).toNat at hcol
  simp only [stripSet, Set.mem_ofPred_eq] at hp hq
  have hp_r : (((p.1 - p.2) % (n : ℤ)).toNat : ℤ) = p.1 - p.2 := by
    rw [Int.emod_eq_of_lt hp.1 hp.2, Int.toNat_of_nonneg hp.1]
  have hq_r : (((q.1 - q.2) % (n : ℤ)).toNat : ℤ) = q.1 - q.2 := by
    rw [Int.emod_eq_of_lt hq.1 hq.2, Int.toNat_of_nonneg hq.1]
  have hpm : 0 ≤ (p.1 + p.2) % ((2 * m : ℕ) : ℤ) :=
    Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (NeZero.ne (2 * m)))
  have hqm : 0 ≤ (q.1 + q.2) % ((2 * m : ℕ) : ℤ) :=
    Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (NeZero.ne (2 * m)))
  have hrem : (p.1 + p.2) % ((2 * m : ℕ) : ℤ) = (q.1 + q.2) % ((2 * m : ℕ) : ℤ) := by
    have := congrArg (Nat.cast (R := ℤ)) hcol
    rwa [Int.toNat_of_nonneg hpm, Int.toNat_of_nonneg hqm] at this
  have h2m : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
  rw [h2m] at hrem
  have hpdiv := Int.mul_ediv_add_emod (p.1 + p.2) (2 * (m : ℤ))
  have hqdiv := Int.mul_ediv_add_emod (q.1 + q.2) (2 * (m : ℤ))
  let k : ℤ := (p.1 + p.2) / (2 * (m : ℤ)) - (q.1 + q.2) / (2 * (m : ℤ))
  have hsum : (p.1 + p.2) - (q.1 + q.2) = 2 * (k * (m : ℤ)) := by dsimp [k]; nlinarith
  exact ⟨k, Prod.ext (by omega) (by omega)⟩

private def lift {n m : ℕ} (r : Fin n) (c : Fin (2 * m)) : ℤ × ℤ :=
  (((r.val : ℤ) + (c.val : ℤ)) / 2, ((c.val : ℤ) - (r.val : ℤ)) / 2)

private lemma lift_mem_stripSet {n m : ℕ} {r : Fin n} {c : Fin (2 * m)} :
    lift r c ∈ stripSet n := by
  simp only [lift, stripSet, Set.mem_ofPred_eq]
  have hr : (r.val : ℤ) < n := Int.ofNat_lt.mpr r.isLt; omega

private lemma proj_eq_of_diff_sum {n m : ℕ} [NeZero n] [NeZero (2 * m)] {p : ℤ × ℤ}
    {r : Fin n} {c : Fin (2 * m)} (hd : p.1 - p.2 = r.val)
    (hs : ((p.1 + p.2) % ((2 * m : ℕ) : ℤ)).toNat = c.val) : proj n m p = (r, c) := by
  apply Prod.ext <;> apply Fin.ext
  · change ((p.1 - p.2) % (n : ℤ)).toNat = r.val
    rw [hd, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.isLt)]; simp
  · exact hs

private lemma proj_lift {n m : ℕ} [NeZero n] [NeZero (2 * m)] {r : Fin n} {c : Fin (2 * m)}
    (hrc : (r, c) ∈ cylinderEvenPart n m) : proj n m (lift r c) = (r, c) := by
  rw [mem_cylinderEvenPart] at hrc; dsimp only at hrc
  refine proj_eq_of_diff_sum (by simp [lift]; omega) ?_
  rw [show (lift r c).1 + (lift r c).2 = c.val by simp [lift]; omega,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr c.isLt)]; simp

private def oddLift {n m : ℕ} (r : Fin n) (c : Fin (2 * m)) : ℤ × ℤ :=
  (((r.val : ℤ) + (c.val : ℤ) - 1) / 2, ((c.val : ℤ) - (r.val : ℤ) - 1) / 2)

private lemma oddLift_diff_sum {n m : ℕ} {r : Fin n} {c : Fin (2 * m)}
    (hrc : (r, c) ∈ cylinderOddPart n m) :
    (oddLift r c).1 - (oddLift r c).2 = r.val ∧
      (oddLift r c).1 + (oddLift r c).2 = (c.val : ℤ) - 1 := by
  rw [mem_cylinderOddPart] at hrc; dsimp only at hrc; simp only [oddLift]; omega

private lemma proj_oddLift_base {n m : ℕ} [NeZero n] [NeZero (2 * m)] (hm : 2 ≤ m)
    {r : Fin n} {c : Fin (2 * m)} (hrc : (r, c) ∈ cylinderOddPart n m) :
    proj n m (oddLift r c) = (r, c - 1) := by
  obtain ⟨hd, hs⟩ := oddLift_diff_sum hrc
  have h1 : (1 : Fin (2 * m)).val = 1 := Fin.val_one_of_two_le (by omega)
  refine proj_eq_of_diff_sum hd ?_
  rw [hs, Fin.val_sub, h1]
  have hc : c.val < 2 * m := c.isLt
  by_cases hc0 : c.val = 0
  · have hmod : ((-1 : ℤ) % ((2 * m : ℕ) : ℤ)) = ((2 * m : ℕ) : ℤ) - 1 := by
      rw [show (-1 : ℤ) = (((2 * m : ℕ) : ℤ) - 1) + ((2 * m : ℕ) : ℤ) * (-1) by ring,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hc0, Nat.cast_zero, zero_sub, hmod, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega),
      show 2 * m - 1 + c.val = (c.val - 1) + 2 * m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

private lemma proj_oddLift_diag {n m : ℕ} [NeZero n] [NeZero (2 * m)] (hm : 2 ≤ m)
    {r : Fin n} {c : Fin (2 * m)} (hrc : (r, c) ∈ cylinderOddPart n m) :
    proj n m ((oddLift r c).1 + 1, (oddLift r c).2 + 1) = (r, c + 1) := by
  obtain ⟨hd, hs⟩ := oddLift_diff_sum hrc
  have h1 : (1 : Fin (2 * m)).val = 1 := Fin.val_one_of_two_le (by omega)
  refine proj_eq_of_diff_sum (by omega) ?_
  rw [show (oddLift r c).1 + 1 + ((oddLift r c).2 + 1) = (c.val : ℤ) + 1 by omega,
    Fin.val_add, h1]
  have hc : c.val < 2 * m := c.isLt
  by_cases hct : c.val + 1 = 2 * m
  · have hmod : ((c.val : ℤ) + 1) % ((2 * m : ℕ) : ℤ) = 0 := by
      rw [show (c.val : ℤ) + 1 = ((2 * m : ℕ) : ℤ) by omega, Int.emod_self]
    rw [hmod, hct, Nat.mod_self]; simp
  · rw [Int.emod_eq_of_lt (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma proj_oddLift_down {n m : ℕ} [NeZero n] [NeZero (2 * m)]
    {r : Fin n} {c : Fin (2 * m)} (hrc : (r, c) ∈ cylinderOddPart n m) (hr : r.val + 1 < n) :
    proj n m ((oddLift r c).1 + 1, (oddLift r c).2) = (⟨r.val + 1, hr⟩, c) := by
  obtain ⟨hd, hs⟩ := oddLift_diff_sum hrc
  refine proj_eq_of_diff_sum (by dsimp only [Fin.val_mk]; push_cast; omega) ?_
  rw [show (oddLift r c).1 + 1 + (oddLift r c).2 = (c.val : ℤ) by omega,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr c.isLt)]; simp

private lemma proj_oddLift_up {n m : ℕ} [NeZero n] [NeZero (2 * m)]
    {r : Fin n} {c : Fin (2 * m)} (hrc : (r, c) ∈ cylinderOddPart n m) (hr : 0 < r.val) :
    proj n m ((oddLift r c).1, (oddLift r c).2 + 1) = (⟨r.val - 1, by omega⟩, c) := by
  obtain ⟨hd, hs⟩ := oddLift_diff_sum hrc
  refine proj_eq_of_diff_sum
    (by dsimp only [Fin.val_mk]; rw [Nat.cast_sub hr, Nat.cast_one]; omega) ?_
  rw [show (oddLift r c).1 + ((oddLift r c).2 + 1) = (c.val : ℤ) by omega,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr c.isLt)]; simp

private def oddQuad (u₀ v₀ : ℤ) : Set (ℤ × ℤ) :=
  {(u₀, v₀), (u₀ + 1, v₀), (u₀, v₀ + 1), (u₀ + 1, v₀ + 1)}

private lemma proj_injOn_oddQuad {n m : ℕ} [NeZero n] [NeZero (2 * m)] (hm : 2 ≤ m)
    (u₀ v₀ : ℤ) : Set.InjOn (proj n m) (oddQuad u₀ v₀ ∩ stripSet n) := by
  intro p hp q hq heq
  rw [proj_eq_proj_iff_of_mem_stripSet hp.2 hq.2] at heq
  obtain ⟨k, hk⟩ := heq
  have hp_bd : u₀ ≤ p.1 ∧ p.1 ≤ u₀ + 1 := by rcases hp.1 with h | h | h | h <;> rw [h] <;> omega
  have hq_bd : u₀ ≤ q.1 ∧ q.1 ≤ u₀ + 1 := by rcases hq.1 with h | h | h | h <;> rw [h] <;> omega
  have hkm : p.1 - q.1 = k * m := by rw [hk]; ring
  have hk0 : k = 0 := by
    by_contra hk0
    rcases le_or_gt k (-1) with hkneg | hkpos
    · have : k * (m : ℤ) ≤ -(m : ℤ) := by nlinarith
      omega
    · have hk1 : 1 ≤ k := by omega
      have : (m : ℤ) ≤ k * (m : ℤ) := by nlinarith
      omega
  simp [hk, hk0]

private lemma adj_proj_of_mem_oddQuad {n m : ℕ} [NeZero n] [NeZero (2 * m)] (hm : 2 ≤ m)
    {r : Fin n} {c : Fin (2 * m)} (hrc : (r, c) ∈ cylinderOddPart n m)
    {q : ℤ × ℤ} (hq : q ∈ oddQuad (oddLift r c).1 (oddLift r c).2 ∩ stripSet n) :
    (pathGraph n □ cycleGraph (2 * m)).Adj (r, c) (proj n m q) := by
  obtain ⟨hd, _⟩ := oddLift_diff_sum hrc
  have hstrip : 0 ≤ q.1 - q.2 ∧ q.1 - q.2 < n := hq.2
  have hm3 : 3 ≤ 2 * m := by omega
  rcases hq.1 with hqeq | hqeq | hqeq | hqeq
  · rw [hqeq, proj_oddLift_base hm hrc, boxProd_adj_right]
    have hadj := TauCeti.cycleGraph_adj_add_one hm3 (c - 1)
    rw [sub_add_cancel] at hadj; exact hadj.symm
  · rw [hqeq]
    have hqstrip : 0 ≤ ((oddLift r c).1 + 1) - (oddLift r c).2 ∧
        ((oddLift r c).1 + 1) - (oddLift r c).2 < n := by simpa [hqeq] using hstrip
    rw [proj_oddLift_down hrc (by omega), boxProd_adj_left, pathGraph_adj]; exact Or.inl rfl
  · rw [hqeq]
    have hqstrip : 0 ≤ (oddLift r c).1 - ((oddLift r c).2 + 1) ∧
        (oddLift r c).1 - ((oddLift r c).2 + 1) < n := by simpa [hqeq] using hstrip
    rw [proj_oddLift_up hrc (by omega), boxProd_adj_left, pathGraph_adj]
    refine Or.inr ?_; change r.val - 1 + 1 = r.val; omega
  · rw [hqeq, proj_oddLift_diag hm hrc, boxProd_adj_right]
    exact TauCeti.cycleGraph_adj_add_one hm3 c

private lemma exists_oddQuad_proj_eq_of_adj {n m : ℕ} [NeZero n] [NeZero (2 * m)] (hm : 2 ≤ m)
    {r : Fin n} {c : Fin (2 * m)} (hrc : (r, c) ∈ cylinderOddPart n m)
    {w : Fin n × Fin (2 * m)} (hw : (pathGraph n □ cycleGraph (2 * m)).Adj (r, c) w) :
    ∃ q ∈ oddQuad (oddLift r c).1 (oddLift r c).2 ∩ stripSet n, proj n m q = w := by
  obtain ⟨hd, _⟩ := oddLift_diff_sum hrc
  rw [boxProd_adj] at hw
  rcases hw with ⟨hpath, hcol⟩ | ⟨hcyc, hrow⟩
  · dsimp only at hcol; rw [pathGraph_adj] at hpath
    rcases hpath with hr1 | hr2
    · dsimp only at hr1
      have hlt : r.val + 1 < n := by have := w.1.isLt; omega
      refine ⟨((oddLift r c).1 + 1, (oddLift r c).2),
        ⟨Or.inr (Or.inl rfl), by change 0 ≤ _ ∧ _ < (n : ℤ); omega⟩, ?_⟩
      rw [proj_oddLift_down hrc hlt]
      apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> [exact hr1; exact congrArg Fin.val hcol]
    · dsimp only at hr2
      refine ⟨((oddLift r c).1, (oddLift r c).2 + 1),
        ⟨Or.inr (Or.inr (Or.inl rfl)), by change 0 ≤ _ ∧ _ < (n : ℤ); omega⟩, ?_⟩
      rw [proj_oddLift_up hrc (by omega)]
      apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> [omega; exact congrArg Fin.val hcol]
  · dsimp only at hrow
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcyc with h1 | h2
    · refine ⟨((oddLift r c).1 + 1, (oddLift r c).2 + 1),
        ⟨Or.inr (Or.inr (Or.inr rfl)), by have := r.isLt; change 0 ≤ _ ∧ _ < (n : ℤ); omega⟩, ?_⟩
      rw [proj_oddLift_diag hm hrc]
      apply Prod.ext <;> apply Fin.ext <;> dsimp only <;>
        [exact congrArg Fin.val hrow; exact congrArg Fin.val h1.symm]
    · refine ⟨(oddLift r c),
        ⟨Or.inl rfl, by have := r.isLt; change 0 ≤ _ ∧ _ < (n : ℤ); omega⟩, ?_⟩
      rw [proj_oddLift_base hm hrc]
      apply Prod.ext <;> apply Fin.ext <;> dsimp only <;>
        [exact congrArg Fin.val hrow; exact congrArg Fin.val (eq_sub_of_add_eq h2.symm).symm]

private inductive StripBox (n : ℕ) where
  | top (a b : ℤ) (hab : a ≤ b) (hbn : b - a < (n : ℤ) - 1)
  | bot (a b : ℤ) (hab : a ≤ b) (hbn : b - a < (n : ℤ) - 1)
  | rect (u₁ u₂ v₁ v₂ : ℤ) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
      (htop : v₂ < u₁) (hbot : u₂ - v₁ < (n : ℤ) - 1)

private def StripBox.pts {n : ℕ} : StripBox n → Set (ℤ × ℤ)
  | .top a b _ _ => {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}
  | .bot a b _ _ =>
      {p | a ≤ p.2 ∧ p.2 ≤ b ∧ a + ((n : ℤ) - 1) ≤ p.1 ∧
        p.1 ≤ b + ((n : ℤ) - 1) ∧ p.1 - p.2 ≤ (n : ℤ) - 1}
  | .rect u₁ u₂ v₁ v₂ _ _ _ _ => {p | u₁ ≤ p.1 ∧ p.1 ≤ u₂ ∧ v₁ ≤ p.2 ∧ p.2 ≤ v₂}

private def StripBox.weight {n : ℕ} : StripBox n → ℕ
  | .top a b _ _ => (b - a + 1).toNat
  | .bot a b _ _ => (b - a + 1).toNat
  | .rect u₁ u₂ v₁ v₂ _ _ _ _ => ((u₂ - u₁) + (v₂ - v₁) + 1).toNat

private def StripBox.shift {n : ℕ} (k : ℤ) (m : ℕ) : StripBox n → StripBox n
  | .top a b hab hbn => .top (a + k * m) (b + k * m) (by omega) (by omega)
  | .bot a b hab hbn => .bot (a + k * m) (b + k * m) (by omega) (by omega)
  | .rect u₁ u₂ v₁ v₂ hu hv htop hbot =>
      .rect (u₁ + k * m) (u₂ + k * m) (v₁ + k * m) (v₂ + k * m)
        (by omega) (by omega) (by omega) (by omega)

private lemma StripBox.mem_shift_iff {n : ℕ} (B : StripBox n) (k : ℤ) (m : ℕ) (p : ℤ × ℤ) :
    p ∈ (B.shift k m).pts ↔ (p.1 - k * m, p.2 - k * m) ∈ B.pts := by
  cases B <;> simp only [StripBox.shift, StripBox.pts, Set.mem_ofPred_eq] <;> omega

private lemma StripBox.weight_shift {n : ℕ} (B : StripBox n) (k : ℤ) (m : ℕ) :
    (B.shift k m).weight = B.weight := by
  cases B <;> simp [StripBox.shift, StripBox.weight]

private lemma StripBox.one_le_weight {n : ℕ} (B : StripBox n) : 1 ≤ B.weight := by
  cases B <;> simp only [StripBox.weight] <;> omega

private lemma StripBox.weight_lt {n : ℕ} (B : StripBox n) : B.weight < n := by
  cases B <;> simp only [StripBox.weight] <;> omega

private lemma StripBox.pts_subset_stripSet {n : ℕ} (B : StripBox n) :
    B.pts ⊆ stripSet n := by
  intro p hp
  cases B <;> simp only [StripBox.pts, stripSet, Set.mem_ofPred_eq] at hp ⊢ <;> omega

private lemma StripBox.exists_row_interval {n : ℕ} (B : StripBox n) :
    ∃ r₀ : ℤ, ∀ p ∈ B.pts, r₀ ≤ p.1 - p.2 ∧ p.1 - p.2 < r₀ + (B.weight : ℤ) := by
  cases B with
  | top a b _ _ =>
    exact ⟨0, fun p hp ↦ (by
      simp only [StripBox.pts, StripBox.weight, Set.mem_ofPred_eq] at hp ⊢; omega)⟩
  | bot a b _ _ =>
    exact ⟨(n : ℤ) - 1 - (b - a), fun p hp ↦ (by
      simp only [StripBox.pts, StripBox.weight, Set.mem_ofPred_eq] at hp ⊢; omega)⟩
  | rect u₁ u₂ v₁ v₂ _ _ _ _ =>
    exact ⟨u₁ - v₂, fun p hp ↦ (by
      simp only [StripBox.pts, StripBox.weight, Set.mem_ofPred_eq] at hp ⊢; omega)⟩

private lemma StripBox.exists_col_interval {n : ℕ} (B : StripBox n) :
    ∃ c₀ : ℤ, ∀ p ∈ B.pts,
      c₀ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ c₀ + 2 * ((B.weight : ℤ) - 1) := by
  cases B with
  | top a b _ _ =>
    exact ⟨2 * a, fun p hp ↦ (by
      simp only [StripBox.pts, StripBox.weight, Set.mem_ofPred_eq] at hp ⊢; omega)⟩
  | bot a b _ _ =>
    exact ⟨2 * a + ((n : ℤ) - 1), fun p hp ↦ (by
      simp only [StripBox.pts, StripBox.weight, Set.mem_ofPred_eq] at hp ⊢; omega)⟩
  | rect u₁ u₂ v₁ v₂ _ _ _ _ =>
    exact ⟨u₁ + v₁, fun p hp ↦ (by
      simp only [StripBox.pts, StripBox.weight, Set.mem_ofPred_eq] at hp ⊢; omega)⟩

private lemma card_triFinset (w : ℕ) :
    ((Finset.range w ×ˢ Finset.range w).filter fun p : ℕ × ℕ ↦ p.2 ≤ p.1).card =
      w * (w + 1) / 2 := by
  induction w with
  | zero => simp
  | succ w ih =>
    let T := fun k ↦ (Finset.range k ×ˢ Finset.range k).filter fun p : ℕ × ℕ ↦ p.2 ≤ p.1
    let D := (Finset.range (w + 1)).image fun y ↦ (w, y)
    have hEq : T (w + 1) = T w ∪ D := by
      ext ⟨x, y⟩
      simp only [T, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_image]
      refine ⟨fun ⟨⟨hx, hy⟩, hyx⟩ ↦ if hxw : x = w then Or.inr ⟨y, by omega, by simp [hxw]⟩
        else Or.inl ⟨⟨by omega, by omega⟩, hyx⟩, fun h ↦ ?_⟩
      rcases h with ⟨⟨hx, hy⟩, hyx⟩ | ⟨y', hy', heq⟩
      · exact ⟨⟨by omega, by omega⟩, hyx⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; exact ⟨⟨by omega, hy'⟩, by omega⟩
    have hdisj : Disjoint (T w) D := Finset.disjoint_left.mpr fun ⟨x, y⟩ hT hD ↦ by
      simp only [T, D, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_image] at hT hD
      obtain ⟨y', _, heq⟩ := hD; obtain ⟨rfl, _⟩ := Prod.ext_iff.mp heq; omega
    have hDcard : D.card = w + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
        Finset.card_range]
    change (T (w + 1)).card = (w + 1) * (w + 1 + 1) / 2
    rw [hEq, Finset.card_union_of_disjoint hdisj, ih, hDcard,
      show w * (w + 1) / 2 + (w + 1) = (w * (w + 1) + (w + 1) * 2) / 2 from
        (Nat.add_mul_div_right _ _ (by decide)).symm,
      show w * (w + 1) + (w + 1) * 2 = (w + 1) * (w + 1 + 1) by ring]

private lemma finite_ncard_le_tri (w : ℕ) (f : ℕ × ℕ → ℤ × ℤ) (A : Set (ℤ × ℤ))
    (hA : ∀ p ∈ A, ∃ x ∈ (Finset.range w ×ˢ Finset.range w).filter
      (fun q : ℕ × ℕ ↦ q.2 ≤ q.1), f x = p) :
    A.Finite ∧ A.ncard ≤ w * (w + 1) / 2 := by
  let S := ((Finset.range w ×ˢ Finset.range w).filter fun q : ℕ × ℕ ↦ q.2 ≤ q.1).image f
  have hsub : A ⊆ (S : Set (ℤ × ℤ)) := fun p hp ↦ by
    obtain ⟨x, hx, rfl⟩ := hA p hp; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f hx)
  refine ⟨S.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub S.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]; exact Finset.card_image_le.trans (by rw [card_triFinset])

private lemma StripBox.pts_finite_and_ncard_le {n : ℕ} (B : StripBox n) :
    B.pts.Finite ∧ B.pts.ncard ≤ B.weight * (B.weight + 1) / 2 := by
  cases B with
  | top a b hab hbn =>
    refine finite_ncard_le_tri (b - a + 1).toNat (fun p ↦ (a + p.1, a + p.2)) _ fun p hp ↦ ?_
    simp only [StripBox.pts, Set.mem_ofPred_eq] at hp
    refine ⟨((p.1 - a).toNat, (p.2 - a).toNat), ?_, Prod.ext (by omega) (by omega)⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  | bot a b hab hbn =>
    refine finite_ncard_le_tri (b - a + 1).toNat
      (fun p ↦ (a + ((n : ℤ) - 1) + p.2, a + p.1)) _ fun p hp ↦ ?_
    simp only [StripBox.pts, Set.mem_ofPred_eq] at hp
    refine ⟨((p.2 - a).toNat, (p.1 - (a + ((n : ℤ) - 1))).toNat), ?_,
      Prod.ext (by omega) (by omega)⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  | rect u₁ u₂ v₁ v₂ hu hv htop hbot =>
    let dx := (u₂ - u₁).toNat; let dy := (v₂ - v₁).toNat
    let S : Finset (ℤ × ℤ) :=
      (Finset.range (dx + 1) ×ˢ Finset.range (dy + 1)).image fun p ↦ (u₁ + p.1, v₁ + p.2)
    have hsub : (StripBox.rect u₁ u₂ v₁ v₂ hu hv htop hbot).pts ⊆ (S : Set (ℤ × ℤ)) := fun p hp ↦ by
      simp only [StripBox.pts, Set.mem_ofPred_eq] at hp
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨((p.1 - u₁).toNat, (p.2 - v₁).toNat), ?_, Prod.ext (by omega) (by omega)⟩
      simp only [Finset.mem_product, Finset.mem_range, dx, dy]; omega
    refine ⟨S.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub S.finite_toSet).trans ?_⟩
    rw [Set.ncard_coe_finset]
    have hcard : S.card ≤ (dx + 1) * (dy + 1) :=
      Finset.card_image_le.trans (by simp [Finset.card_product])
    have hw : (StripBox.rect u₁ u₂ v₁ v₂ hu hv htop hbot).weight = dx + dy + 1 := by
      simp only [StripBox.weight, dx, dy]; omega
    rw [hw]; exact hcard.trans ((Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith))

private lemma StripBox.proj_ncard_le {n m : ℕ} [NeZero n] [NeZero (2 * m)] (B : StripBox n) :
    (proj n m '' B.pts).ncard ≤ B.weight * (B.weight + 1) / 2 :=
  (Set.ncard_image_le B.pts_finite_and_ncard_le.1).trans B.pts_finite_and_ncard_le.2

private lemma StripBox.rows_ncard_le {n m : ℕ} [NeZero n] [NeZero (2 * m)] (B : StripBox n) :
    (Prod.fst '' (proj n m '' B.pts)).ncard ≤ B.weight := by
  obtain ⟨r₀, hr₀⟩ := B.exists_row_interval
  let S : Finset (Fin n) := (Finset.range B.weight).image fun i : ℕ ↦ projRow n (r₀ + (i : ℤ), 0)
  have hsub : Prod.fst '' (proj n m '' B.pts) ⊆ (S : Set (Fin n)) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hpr := hr₀ p hp
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(p.1 - p.2 - r₀).toNat, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
    change ((r₀ + ((p.1 - p.2 - r₀).toNat : ℤ) - 0) % (n : ℤ)).toNat =
      ((p.1 - p.2) % (n : ℤ)).toNat
    rw [show r₀ + ((p.1 - p.2 - r₀).toNat : ℤ) - 0 = p.1 - p.2 by omega]
  exact (Set.ncard_le_ncard hsub S.finite_toSet).trans
    (by rw [Set.ncard_coe_finset]; exact Finset.card_image_le.trans (by simp))

private lemma StripBox.cols_ncard_le {n m : ℕ} [NeZero n] [NeZero (2 * m)] (B : StripBox n) :
    (Prod.snd '' (proj n m '' B.pts)).ncard ≤ 2 * B.weight - 1 := by
  obtain ⟨c₀, hc₀⟩ := B.exists_col_interval
  have hw := B.one_le_weight
  let S : Finset (Fin (2 * m)) :=
    (Finset.range (2 * B.weight - 1)).image fun i : ℕ ↦ projCol m (c₀ + (i : ℤ), 0)
  have hsub : Prod.snd '' (proj n m '' B.pts) ⊆ (S : Set (Fin (2 * m))) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hpc := hc₀ p hp
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(p.1 + p.2 - c₀).toNat, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
    change ((c₀ + ((p.1 + p.2 - c₀).toNat : ℤ) + 0) % ((2 * m : ℕ) : ℤ)).toNat =
      ((p.1 + p.2) % ((2 * m : ℕ) : ℤ)).toNat
    rw [show c₀ + ((p.1 + p.2 - c₀).toNat : ℤ) + 0 = p.1 + p.2 by omega]
  exact (Set.ncard_le_ncard hsub S.finite_toSet).trans
    (by rw [Set.ncard_coe_finset]; exact Finset.card_image_le.trans (by simp))

private def Touch (n : ℕ) (A B : Set (ℤ × ℤ)) : Prop :=
  ∃ p ∈ A, ∃ q ∈ B,
    Int.natAbs (p.1 - q.1) + Int.natAbs (p.2 - q.2) ≤ 1 ∨
      (p.1 - p.2 = q.1 - q.2 ∧ (p.1 - p.2 = 0 ∨ p.1 - p.2 = (n : ℤ) - 1) ∧
        Int.natAbs (p.1 - q.1) ≤ 1)

private lemma Touch.symm {n : ℕ} {A B : Set (ℤ × ℤ)} (h : Touch n A B) : Touch n B A := by
  obtain ⟨p, hp, q, hq, htouch⟩ := h
  refine ⟨q, hq, p, hp, ?_⟩
  rcases htouch with h1 | ⟨h2a, h2b, h2c⟩ <;>
    [exact Or.inl (by omega); exact Or.inr ⟨h2a.symm, h2a ▸ h2b, by omega⟩]

private lemma Touch.shift_box {n : ℕ} {B₁ B₂ : StripBox n} {k₁ k₂ : ℤ} {m : ℕ}
    (h : Touch n (B₁.shift k₁ m).pts (B₂.shift k₂ m).pts) :
    Touch n B₁.pts (B₂.shift (k₂ - k₁) m).pts := by
  obtain ⟨p, hp, q, hq, htouch⟩ := h
  rw [StripBox.mem_shift_iff] at hp hq
  refine ⟨(p.1 - k₁ * m, p.2 - k₁ * m), hp, (q.1 - k₁ * m, q.2 - k₁ * m), ?_, ?_⟩
  · rw [StripBox.mem_shift_iff]
    simpa [show q.1 - k₁ * m - (k₂ - k₁) * m = q.1 - k₂ * m by ring,
      show q.2 - k₁ * m - (k₂ - k₁) * m = q.2 - k₂ * m by ring] using hq
  · rcases htouch with h1 | ⟨h2a, h2b, h2c⟩ <;>
      [exact Or.inl (by omega); exact Or.inr ⟨by omega, by omega, by omega⟩]

private lemma no_self_touch_of_shift_ne_zero {n m : ℕ} (hm : n ≤ m) (B : StripBox n)
    {k : ℤ} (hk : k ≠ 0) : ¬ Touch n B.pts (B.shift k m).pts := by
  rintro ⟨p, hp, q, hq, htouch⟩
  rw [StripBox.mem_shift_iff] at hq
  obtain ⟨c₀, hc₀⟩ := B.exists_col_interval
  have hp_c := hc₀ p hp; have hq_c := hc₀ _ hq
  have hwb : (B.weight : ℤ) < n := Int.ofNat_lt.mpr B.weight_lt
  have hnm : (n : ℤ) ≤ m := Int.ofNat_le.mpr hm
  have htouch_c : Int.natAbs ((p.1 + p.2) - (q.1 + q.2)) ≤ 2 := by
    rcases htouch with h1 | ⟨h2a, _, h2c⟩ <;> omega
  have hgap : 4 ≤ Int.natAbs ((p.1 + p.2) - (q.1 + q.2)) := by
    rcases le_or_gt k (-1) with hkneg | hkpos
    · have : k * (m : ℤ) ≤ -(m : ℤ) := by nlinarith;
      omega
    · have hk1 : 1 ≤ k := by omega
      have : (m : ℤ) ≤ k * (m : ℤ) := by nlinarith
      omega
  omega

private lemma merge_top_rect {n : ℕ} (a b : ℤ) (hab : a ≤ b) (hbn : b - a < (n : ℤ) - 1)
    (u₁ u₂ v₁ v₂ : ℤ) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) (htop : v₂ < u₁)
    (hbot : u₂ - v₁ < (n : ℤ) - 1)
    (hw : (StripBox.top a b hab hbn).weight +
      (StripBox.rect u₁ u₂ v₁ v₂ hu hv htop hbot).weight < n)
    (ht : Touch n (StripBox.top a b hab hbn).pts
      (StripBox.rect u₁ u₂ v₁ v₂ hu hv htop hbot).pts) :
    ∃ B : StripBox n,
      (StripBox.top a b hab hbn).pts ∪ (StripBox.rect u₁ u₂ v₁ v₂ hu hv htop hbot).pts ⊆
        B.pts ∧
      B.weight ≤ (StripBox.top a b hab hbn).weight +
        (StripBox.rect u₁ u₂ v₁ v₂ hu hv htop hbot).weight := by
  obtain ⟨p, hp, q, hq, htouch⟩ := ht
  simp only [StripBox.pts, Set.mem_ofPred_eq] at hp hq; simp only [StripBox.weight] at hw ⊢
  have hdiff : Int.natAbs (p.1 - q.1) + Int.natAbs (p.2 - q.2) ≤ 1 := by
    rcases htouch with h1 | h2 <;> [exact h1; omega]
  refine ⟨.top (min a v₁) (max b u₂) (by omega) (by omega), fun r hr ↦ ?_,
    by dsimp only [StripBox.weight]; omega⟩
  simp only [Set.mem_union, StripBox.pts, Set.mem_ofPred_eq] at hr ⊢
  rcases hr with hr | hr <;> omega

private lemma merge_bot_rect {n : ℕ} (a b : ℤ) (hab : a ≤ b) (hbn : b - a < (n : ℤ) - 1)
    (u₁ u₂ v₁ v₂ : ℤ) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) (htop : v₂ < u₁)
    (hbot : u₂ - v₁ < (n : ℤ) - 1)
    (hw : (StripBox.bot a b hab hbn).weight +
      (StripBox.rect u₁ u₂ v₁ v₂ hu hv htop hbot).weight < n)
    (ht : Touch n (StripBox.bot a b hab hbn).pts
      (StripBox.rect u₁ u₂ v₁ v₂ hu hv htop hbot).pts) :
    ∃ B : StripBox n,
      (StripBox.bot a b hab hbn).pts ∪ (StripBox.rect u₁ u₂ v₁ v₂ hu hv htop hbot).pts ⊆
        B.pts ∧
      B.weight ≤ (StripBox.bot a b hab hbn).weight +
        (StripBox.rect u₁ u₂ v₁ v₂ hu hv htop hbot).weight := by
  obtain ⟨p, hp, q, hq, htouch⟩ := ht
  simp only [StripBox.pts, Set.mem_ofPred_eq] at hp hq; simp only [StripBox.weight] at hw ⊢
  have hdiff : Int.natAbs (p.1 - q.1) + Int.natAbs (p.2 - q.2) ≤ 1 := by
    rcases htouch with h1 | h2 <;> [exact h1; omega]
  refine ⟨.bot (min a (u₁ - ((n : ℤ) - 1))) (max b v₂) (by omega) (by omega),
    fun r hr ↦ ?_, by dsimp only [StripBox.weight]; omega⟩
  simp only [Set.mem_union, StripBox.pts, Set.mem_ofPred_eq] at hr ⊢
  rcases hr with hr | hr <;> omega

private lemma merge_of_touch {n : ℕ} (B₁ B₂ : StripBox n)
    (hw : B₁.weight + B₂.weight < n) (ht : Touch n B₁.pts B₂.pts) :
    ∃ B : StripBox n, B₁.pts ∪ B₂.pts ⊆ B.pts ∧ B.weight ≤ B₁.weight + B₂.weight := by
  cases B₁ with
  | top a₁ b₁ hab₁ hbn₁ =>
    cases B₂ with
    | top a₂ b₂ hab₂ hbn₂ =>
      obtain ⟨p, hp, q, hq, htouch⟩ := ht
      simp only [StripBox.pts, Set.mem_ofPred_eq] at hp hq; simp only [StripBox.weight] at hw ⊢
      have hpq : Int.natAbs (p.1 - q.1) ≤ 1 := by rcases htouch with h1 | h2 <;> omega
      refine ⟨.top (min a₁ a₂) (max b₁ b₂) (by omega) (by omega), fun r hr ↦ ?_,
        by dsimp only [StripBox.weight]; omega⟩
      simp only [Set.mem_union, StripBox.pts, Set.mem_ofPred_eq] at hr ⊢
      rcases hr with hr | hr <;> omega
    | bot a₂ b₂ hab₂ hbn₂ =>
      obtain ⟨p, hp, q, hq, htouch⟩ := ht
      simp only [StripBox.pts, Set.mem_ofPred_eq] at hp hq; simp only [StripBox.weight] at hw
      rcases htouch with h1 | h2 <;> omega
    | rect u₁ u₂ v₁ v₂ hu hv htop hbot =>
      exact merge_top_rect a₁ b₁ hab₁ hbn₁ u₁ u₂ v₁ v₂ hu hv htop hbot hw ht
  | bot a₁ b₁ hab₁ hbn₁ =>
    cases B₂ with
    | top a₂ b₂ hab₂ hbn₂ =>
      obtain ⟨p, hp, q, hq, htouch⟩ := ht
      simp only [StripBox.pts, Set.mem_ofPred_eq] at hp hq; simp only [StripBox.weight] at hw
      rcases htouch with h1 | h2 <;> omega
    | bot a₂ b₂ hab₂ hbn₂ =>
      obtain ⟨p, hp, q, hq, htouch⟩ := ht
      simp only [StripBox.pts, Set.mem_ofPred_eq] at hp hq; simp only [StripBox.weight] at hw ⊢
      have hpq : Int.natAbs (p.2 - q.2) ≤ 1 := by rcases htouch with h1 | h2 <;> omega
      refine ⟨.bot (min a₁ a₂) (max b₁ b₂) (by omega) (by omega), fun r hr ↦ ?_,
        by dsimp only [StripBox.weight]; omega⟩
      simp only [Set.mem_union, StripBox.pts, Set.mem_ofPred_eq] at hr ⊢
      rcases hr with hr | hr <;> omega
    | rect u₁ u₂ v₁ v₂ hu hv htop hbot =>
      exact merge_bot_rect a₁ b₁ hab₁ hbn₁ u₁ u₂ v₁ v₂ hu hv htop hbot hw ht
  | rect u₁ u₂ v₁ v₂ hu hv htop hbot =>
    cases B₂ with
    | top a₂ b₂ hab₂ hbn₂ =>
      obtain ⟨B, hsub, hwt⟩ := merge_top_rect a₂ b₂ hab₂ hbn₂ u₁ u₂ v₁ v₂ hu hv htop hbot
        (by rw [Nat.add_comm]; exact hw) ht.symm
      exact ⟨B, Set.union_comm _ _ ▸ hsub, Nat.add_comm _ _ ▸ hwt⟩
    | bot a₂ b₂ hab₂ hbn₂ =>
      obtain ⟨B, hsub, hwt⟩ := merge_bot_rect a₂ b₂ hab₂ hbn₂ u₁ u₂ v₁ v₂ hu hv htop hbot
        (by rw [Nat.add_comm]; exact hw) ht.symm
      exact ⟨B, Set.union_comm _ _ ▸ hsub, Nat.add_comm _ _ ▸ hwt⟩
    | rect u₁' u₂' v₁' v₂' hu' hv' htop' hbot' =>
      obtain ⟨p, hp, q, hq, htouch⟩ := ht
      simp only [StripBox.pts, Set.mem_ofPred_eq] at hp hq; simp only [StripBox.weight] at hw ⊢
      have hdiff : Int.natAbs (p.1 - q.1) + Int.natAbs (p.2 - q.2) ≤ 1 := by
        rcases htouch with h1 | h2 <;> [exact h1; omega]
      let U₁ := min u₁ u₁'; let U₂ := max u₂ u₂'
      let V₁ := min v₁ v₁'; let V₂ := max v₂ v₂'
      have hsum : (U₂ - U₁) + (V₂ - V₁) + 1 ≤
          ((u₂ - u₁) + (v₂ - v₁) + 1) + ((u₂' - u₁') + (v₂' - v₁') + 1) := by omega
      by_cases htopU : V₂ < U₁
      · by_cases hbotU : U₂ - V₁ < (n : ℤ) - 1
        · refine ⟨.rect U₁ U₂ V₁ V₂ (by omega) (by omega) htopU hbotU, fun r hr ↦ ?_,
            by dsimp [StripBox.weight]; omega⟩
          simp only [Set.mem_union, StripBox.pts, Set.mem_ofPred_eq] at hr ⊢
          rcases hr with hr | hr <;> omega
        · refine ⟨.bot (U₁ - ((n : ℤ) - 1)) V₂ (by omega) (by omega), fun r hr ↦ ?_,
            by dsimp [StripBox.weight]; omega⟩
          simp only [Set.mem_union, StripBox.pts, Set.mem_ofPred_eq] at hr ⊢
          rcases hr with hr | hr <;> omega
      · refine ⟨.top V₁ U₂ (by omega) (by omega), fun r hr ↦ ?_,
          by dsimp [StripBox.weight]; omega⟩
        simp only [Set.mem_union, StripBox.pts, Set.mem_ofPred_eq] at hr ⊢
        rcases hr with hr | hr <;> omega

private def coverSet (n m : ℕ) [NeZero n] [NeZero (2 * m)] (L : List (StripBox n)) :
    Set (Fin n × Fin (2 * m)) :=
  {x | ∃ B ∈ L, ∃ p ∈ B.pts, proj n m p = x}

private lemma list_decomp_lt {α : Type*} (L : List α) {i j : ℕ} (hi : i < j) (hj : j < L.length) :
    L = L.take i ++ L[i] :: (L.drop (i + 1)).take (j - i - 1) ++ L[j] :: L.drop (j + 1) := by
  have h1 : L = L.take i ++ L.drop i := (List.take_append_drop i L).symm
  have h2 : L.drop i = L[i] :: L.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
  have h3 : L.drop (i + 1) =
      (L.drop (i + 1)).take (j - i - 1) ++ (L.drop (i + 1)).drop (j - i - 1) :=
    (List.take_append_drop _ _).symm
  have h4 : (L.drop (i + 1)).drop (j - i - 1) = L.drop j := by
    rw [List.drop_drop]; congr 1; omega
  have h5 : L.drop j = L[j] :: L.drop (j + 1) := List.drop_eq_getElem_cons hj
  conv_lhs => rw [h1, h2, h3, h4, h5]
  simp [List.append_assoc]

private lemma sum_map_weight_decomp {n : ℕ} (L : List (StripBox n)) {i j : ℕ} (hi : i < j)
    (hj : j < L.length) :
    (L.map StripBox.weight).sum = L[i].weight + L[j].weight +
      ((L.take i ++ (L.drop (i + 1)).take (j - i - 1) ++ L.drop (j + 1)).map
        StripBox.weight).sum := by
  conv_lhs => rw [list_decomp_lt L hi hj]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega

private lemma reduceBoxes {n m : ℕ} [NeZero n] [NeZero (2 * m)] :
    ∀ k : ℕ, ∀ L : List (StripBox n), L.length ≤ k →
      (L.map StripBox.weight).sum < n →
      ∃ L' : List (StripBox n),
        (L ≠ [] → L' ≠ []) ∧
        (L'.map StripBox.weight).sum ≤ (L.map StripBox.weight).sum ∧
        coverSet n m L ⊆ coverSet n m L' ∧
        ∀ i j : Fin L'.length, i ≠ j → ∀ s : ℤ, ¬ Touch n L'[i].pts (L'[j].shift s m).pts
  | 0, L, hk, _ => by
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hL
    exact ⟨[], fun h ↦ absurd rfl h, le_rfl, Set.Subset.rfl, fun i ↦ Fin.elim0 i⟩
  | k + 1, L, hk, hsum => by
    by_cases hdone : ∀ i j : Fin L.length, i ≠ j →
        ∀ s : ℤ, ¬ Touch n L[i].pts (L[j].shift s m).pts
    · exact ⟨L, id, le_rfl, Set.Subset.rfl, hdone⟩
    · push Not at hdone
      obtain ⟨i₀, j₀, hne, s₀, htouch₀⟩ := hdone
      have hex : ∃ i j : Fin L.length, i.val < j.val ∧
          ∃ s : ℤ, Touch n L[i.val].pts (L[j.val].shift s m).pts := by
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact ⟨i₀, j₀, hlt, s₀, htouch₀⟩
        · have hts : Touch n (L[j₀.val].shift s₀ m).pts L[i₀.val].pts := htouch₀.symm
          have h0 : L[i₀.val].shift 0 m = L[i₀.val] := by
            cases L[i₀.val] <;> simp [StripBox.shift]
          have hts' : Touch n (L[j₀.val].shift s₀ m).pts (L[i₀.val].shift 0 m).pts := by
            simpa [h0] using hts
          have hts'' := hts'.shift_box
          simp only [zero_sub] at hts''
          exact ⟨j₀, i₀, hgt, -s₀, hts''⟩
      obtain ⟨i, j, hij, s, ht⟩ := hex
      have hsum_decomp := sum_map_weight_decomp L hij j.isLt
      have hw : L[i.val].weight + (L[j.val].shift s m).weight < n := by
        rw [StripBox.weight_shift]; omega
      obtain ⟨Bnew, hBsub, hBwt⟩ := merge_of_touch L[i.val] (L[j.val].shift s m) hw ht
      rw [StripBox.weight_shift] at hBwt
      let R := L.take i.val ++ (L.drop (i.val + 1)).take (j.val - i.val - 1) ++ L.drop (j.val + 1)
      let L₁ := Bnew :: R
      have hL_len : L.length = R.length + 2 := by
        conv_lhs => rw [list_decomp_lt L hij j.isLt]
        simp only [R, List.length_append, List.length_cons]; omega
      have hL₁_len : L₁.length ≤ k := by simp only [L₁, List.length_cons]; omega
      have hL₁_sum : (L₁.map StripBox.weight).sum ≤ (L.map StripBox.weight).sum := by
        simp only [L₁, R, List.map_cons, List.sum_cons]; omega
      have hcov : coverSet n m L ⊆ coverSet n m L₁ := by
        intro x ⟨B, hBL, p, hp, hpx⟩
        have hBL' : B ∈ L.take i.val ++ L[i.val] ::
            (L.drop (i.val + 1)).take (j.val - i.val - 1) ++ L[j.val] :: L.drop (j.val + 1) := by
          rwa [← list_decomp_lt L hij j.isLt]
        simp only [List.mem_append, List.mem_cons] at hBL'
        rcases hBL' with ((hA | rfl | hM) | rfl | hC)
        · exact ⟨B, List.mem_cons_of_mem _ (by simp [R, hA]), p, hp, hpx⟩
        · exact ⟨Bnew, List.mem_cons_self, p, hBsub (Or.inl hp), hpx⟩
        · exact ⟨B, List.mem_cons_of_mem _ (by simp [R, hM]), p, hp, hpx⟩
        · refine ⟨Bnew, List.mem_cons_self, (p.1 + s * m, p.2 + s * m), ?_, ?_⟩
          · refine hBsub (Or.inr ?_); rw [StripBox.mem_shift_iff]; simpa using hp
          · rw [proj_shift, hpx]
        · exact ⟨B, List.mem_cons_of_mem _ (by simp [R, hC]), p, hp, hpx⟩
      obtain ⟨L', hne', hsum', hcov', hfree'⟩ :=
        reduceBoxes (n := n) (m := m) k L₁ hL₁_len (hL₁_sum.trans_lt hsum)
      exact ⟨L', fun _ ↦ hne' (List.cons_ne_nil _ _), hsum'.trans hL₁_sum, hcov.trans hcov', hfree'⟩

private lemma StripBox.closed_top_Q {n : ℕ} (B : StripBox n) (u₀ v₀ : ℤ) (huv : u₀ = v₀)
    {p₁ p₂ q : ℤ × ℤ}
    (hp₁ : p₁ ∈ ({(u₀, v₀), (u₀ + 1, v₀), (u₀ + 1, v₀ + 1)} : Set (ℤ × ℤ)))
    (hp₂ : p₂ ∈ ({(u₀, v₀), (u₀ + 1, v₀), (u₀ + 1, v₀ + 1)} : Set (ℤ × ℤ)))
    (hq : q ∈ ({(u₀, v₀), (u₀ + 1, v₀), (u₀ + 1, v₀ + 1)} : Set (ℤ × ℤ)))
    (hne : p₁ ≠ p₂) (h1 : p₁ ∈ B.pts) (h2 : p₂ ∈ B.pts) : q ∈ B.pts := by
  cases B <;> simp only [StripBox.pts, Set.mem_ofPred_eq] at h1 h2 ⊢ <;>
    rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl <;>
    (try exact absurd rfl hne) <;> rcases hq with rfl | rfl | rfl <;> omega

private lemma StripBox.closed_bot_Q {n : ℕ} (B : StripBox n) (u₀ v₀ : ℤ)
    (huv : u₀ - v₀ = (n : ℤ) - 1)
    {p₁ p₂ q : ℤ × ℤ}
    (hp₁ : p₁ ∈ ({(u₀, v₀), (u₀, v₀ + 1), (u₀ + 1, v₀ + 1)} : Set (ℤ × ℤ)))
    (hp₂ : p₂ ∈ ({(u₀, v₀), (u₀, v₀ + 1), (u₀ + 1, v₀ + 1)} : Set (ℤ × ℤ)))
    (hq : q ∈ ({(u₀, v₀), (u₀, v₀ + 1), (u₀ + 1, v₀ + 1)} : Set (ℤ × ℤ)))
    (hne : p₁ ≠ p₂) (h1 : p₁ ∈ B.pts) (h2 : p₂ ∈ B.pts) : q ∈ B.pts := by
  cases B <;> simp only [StripBox.pts, Set.mem_ofPred_eq] at h1 h2 ⊢ <;>
    rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl <;>
    (try exact absurd rfl hne) <;> rcases hq with rfl | rfl | rfl <;> omega

private lemma StripBox.closed_mid_Q {n : ℕ} (B : StripBox n) (u₀ v₀ : ℤ)
    (h0 : 0 < u₀ - v₀) (hn : u₀ - v₀ < (n : ℤ) - 1) {q : ℤ × ℤ}
    (hq : q ∈ oddQuad u₀ v₀)
    (hrest : ∀ p ∈ oddQuad u₀ v₀, p ≠ q → p ∈ B.pts) : q ∈ B.pts := by
  have ha := hrest (u₀, v₀) (Or.inl rfl)
  have hb := hrest (u₀ + 1, v₀) (Or.inr (Or.inl rfl))
  have hc := hrest (u₀, v₀ + 1) (Or.inr (Or.inr (Or.inl rfl)))
  have hd := hrest (u₀ + 1, v₀ + 1) (Or.inr (Or.inr (Or.inr rfl)))
  rcases hq with rfl | rfl | rfl | rfl
  · have h1 := hb (fun h ↦ by simp at h); have h2 := hc (fun h ↦ by simp at h)
    have h3 := hd (fun h ↦ by simp at h)
    cases B <;> simp only [StripBox.pts, Set.mem_ofPred_eq] at h1 h2 h3 ⊢ <;> omega
  · have h1 := ha (fun h ↦ by simp at h); have h2 := hc (fun h ↦ by simp at h)
    have h3 := hd (fun h ↦ by simp at h)
    cases B <;> simp only [StripBox.pts, Set.mem_ofPred_eq] at h1 h2 h3 ⊢ <;> omega
  · have h1 := ha (fun h ↦ by simp at h); have h2 := hb (fun h ↦ by simp at h)
    have h3 := hd (fun h ↦ by simp at h)
    cases B <;> simp only [StripBox.pts, Set.mem_ofPred_eq] at h1 h2 h3 ⊢ <;> omega
  · have h1 := ha (fun h ↦ by simp at h); have h2 := hb (fun h ↦ by simp at h)
    have h3 := hc (fun h ↦ by simp at h)
    cases B <;> simp only [StripBox.pts, Set.mem_ofPred_eq] at h1 h2 h3 ⊢ <;> omega

private lemma coverSet_subset_cylinderEvenPart {n m : ℕ} [NeZero n] [NeZero (2 * m)]
    (L : List (StripBox n)) : coverSet n m L ⊆ cylinderEvenPart n m := by
  rintro x ⟨B, _, p, hp, rfl⟩
  exact proj_mem_cylinderEvenPart (B.pts_subset_stripSet hp)

private lemma mem_coverSet_shift_iff {n m : ℕ} [NeZero n] [NeZero (2 * m)]
    (L : List (StripBox n)) {p : ℤ × ℤ} (hp : p ∈ stripSet n) :
    proj n m p ∈ coverSet n m L ↔
      ∃ (i : Fin L.length) (k : ℤ), p ∈ (L[i].shift k m).pts := by
  constructor
  · rintro ⟨B, hB, q, hq, heq⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
    rw [eq_comm, proj_eq_proj_iff_of_mem_stripSet hp (L[i].pts_subset_stripSet hq)] at heq
    obtain ⟨k, hk⟩ := heq
    refine ⟨⟨i, hi⟩, k, ?_⟩
    rw [StripBox.mem_shift_iff]; simpa [hk] using hq
  · rintro ⟨i, k, hp'⟩
    rw [StripBox.mem_shift_iff] at hp'
    refine ⟨L[i], List.getElem_mem i.isLt, (p.1 - k * m, p.2 - k * m), hp', ?_⟩
    simpa using (proj_shift (n := n) (m := m) k (p.1 - k * m, p.2 - k * m)).symm

private lemma same_box_of_touch_point {n m : ℕ} (hm : n ≤ m) (L : List (StripBox n))
    (hfree : ∀ i j : Fin L.length, i ≠ j → ∀ s : ℤ, ¬ Touch n L[i].pts (L[j].shift s m).pts)
    {i₁ i₂ : Fin L.length} {k₁ k₂ : ℤ} {p₁ p₂ : ℤ × ℤ}
    (hp₁ : p₁ ∈ (L[i₁].shift k₁ m).pts) (hp₂ : p₂ ∈ (L[i₂].shift k₂ m).pts)
    (ht : Touch n {p₁} {p₂}) : i₁ = i₂ ∧ k₁ = k₂ := by
  have hbox : Touch n (L[i₁].shift k₁ m).pts (L[i₂].shift k₂ m).pts := by
    obtain ⟨a, ha, b, hb, hab⟩ := ht
    rw [Set.mem_singleton_iff] at ha hb
    exact ⟨a, ha ▸ hp₁, b, hb ▸ hp₂, hab⟩
  have hbox' := hbox.shift_box
  by_cases hij : i₁ = i₂
  · subst hij; refine ⟨rfl, ?_⟩; by_contra hk
    exact no_self_touch_of_shift_ne_zero hm L[i₁] (sub_ne_zero.mpr (Ne.symm hk)) hbox'
  · exact absurd hbox' (hfree i₁ i₂ hij (k₂ - k₁))

private lemma touch_top_pair {n : ℕ} {u₀ v₀ : ℤ} {p₁ p₂ : ℤ × ℤ} (huv : u₀ = v₀)
    (hp₁ : p₁ ∈ ({(u₀, v₀), (u₀ + 1, v₀), (u₀ + 1, v₀ + 1)} : Set (ℤ × ℤ)))
    (hp₂ : p₂ ∈ ({(u₀, v₀), (u₀ + 1, v₀), (u₀ + 1, v₀ + 1)} : Set (ℤ × ℤ))) :
    Touch n {p₁} {p₂} := by
  refine ⟨p₁, rfl, p₂, rfl, ?_⟩
  rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl <;>
    first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, Or.inl (by omega), by omega⟩

private lemma touch_bot_pair {n : ℕ} {u₀ v₀ : ℤ} {p₁ p₂ : ℤ × ℤ} (huv : u₀ - v₀ = (n : ℤ) - 1)
    (hp₁ : p₁ ∈ ({(u₀, v₀), (u₀, v₀ + 1), (u₀ + 1, v₀ + 1)} : Set (ℤ × ℤ)))
    (hp₂ : p₂ ∈ ({(u₀, v₀), (u₀, v₀ + 1), (u₀ + 1, v₀ + 1)} : Set (ℤ × ℤ))) :
    Touch n {p₁} {p₂} := by
  refine ⟨p₁, rfl, p₂, rfl, ?_⟩
  rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl <;>
    first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, Or.inr (by omega), by omega⟩

private lemma mem_box_of_tri_cover {n m : ℕ} (hm : n ≤ m) (L : List (StripBox n))
    (hfree : ∀ i j : Fin L.length, i ≠ j → ∀ s : ℤ, ¬ Touch n L[i].pts (L[j].shift s m).pts)
    [NeZero n] [NeZero (2 * m)] {a b c q₀ : ℤ × ℤ} (hq : q₀ ∈ ({a, b, c} : Set (ℤ × ℤ)))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : ∀ p₁ p₂ : ℤ × ℤ, p₁ ∈ ({a, b, c} : Set (ℤ × ℤ)) →
      p₂ ∈ ({a, b, c} : Set (ℤ × ℤ)) → Touch n {p₁} {p₂})
    (hcov : ∀ p : ℤ × ℤ, p ∈ ({a, b, c} : Set (ℤ × ℤ)) → p ≠ q₀ →
      proj n m p ∈ coverSet n m L ∧ p ∈ stripSet n)
    (hcl : ∀ (B : StripBox n) (p₁ p₂ : ℤ × ℤ),
      p₁ ∈ ({a, b, c} : Set (ℤ × ℤ)) → p₂ ∈ ({a, b, c} : Set (ℤ × ℤ)) →
      p₁ ≠ p₂ → p₁ ∈ B.pts → p₂ ∈ B.pts → q₀ ∈ B.pts) :
    ∃ (i : Fin L.length) (k : ℤ), q₀ ∈ (L[i].shift k m).pts := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hne12, hne1, hne2⟩ :
      ∃ p₁ p₂ : ℤ × ℤ, p₁ ∈ ({a, b, c} : Set (ℤ × ℤ)) ∧ p₂ ∈ ({a, b, c} : Set (ℤ × ℤ)) ∧
        p₁ ≠ p₂ ∧ p₁ ≠ q₀ ∧ p₂ ≠ q₀ := by
    rcases hq with rfl | rfl | rfl
    · exact ⟨b, c, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hbc, hab.symm, hac.symm⟩
    · exact ⟨a, c, Or.inl rfl, Or.inr (Or.inr rfl), hac, hab, hbc.symm⟩
    · exact ⟨a, b, Or.inl rfl, Or.inr (Or.inl rfl), hab, hac, hbc⟩
  have h1p := hcov p₁ hp₁ hne1
  have h2p := hcov p₂ hp₂ hne2
  obtain ⟨i₁, k₁, h1⟩ := (mem_coverSet_shift_iff L h1p.2).mp h1p.1
  obtain ⟨i₂, k₂, h2⟩ := (mem_coverSet_shift_iff L h2p.2).mp h2p.1
  obtain ⟨rfl, rfl⟩ := same_box_of_touch_point hm L hfree h1 h2 (ht p₁ p₂ hp₁ hp₂)
  exact ⟨i₁, k₁, hcl (L[i₁].shift k₁ m) p₁ p₂ hp₁ hp₂ hne12 h1 h2⟩

private lemma coverSet_starForcingStep_subset {n m : ℕ} [NeZero n] [NeZero (2 * m)]
    (hn : 2 ≤ n) (hm : n ≤ m) (L : List (StripBox n))
    (hfree : ∀ i j : Fin L.length, i ≠ j → ∀ s : ℤ, ¬ Touch n L[i].pts (L[j].shift s m).pts) :
    (pathGraph n □ cycleGraph (2 * m)).starForcingStep (coverSet n m L) ⊆ coverSet n m L := by
  have hm2 : 2 ≤ m := by omega
  intro v hv
  rw [mem_starForcingStep] at hv
  rcases hv with hvW | ⟨⟨r, c⟩, hu⟩
  · exact hvW
  · have hstep_even : (pathGraph n □ cycleGraph (2 * m)).starForcingStep (coverSet n m L) ⊆
        cylinderEvenPart n m :=
      (starForcingStep_mono (coverSet_subset_cylinderEvenPart L)).trans
        ((isBipartiteWith_boxProd_pathGraph_cycleGraph n m).starForcingStep_subset fun u ↦
          exists_pair_ne_adj_of_two_le_degree
            (two_le_degree_boxProd_pathGraph_cycleGraph hn hm2 u))
    have hv_even : v ∈ cylinderEvenPart n m :=
      hstep_even ((mem_starForcingStep _ _ _).mpr (Or.inr ⟨(r, c), hu⟩))
    rw [starForces_iff] at hu; rcases hu with ⟨hvW, hadj, huniq⟩
    have hrc : (r, c) ∈ cylinderOddPart n m := by
      rcases (isBipartiteWith_boxProd_pathGraph_cycleGraph n m).mem_of_adj hadj with
        ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h
          (Set.disjoint_left.mp (disjoint_cylinderEvenPart_cylinderOddPart n m) hv_even)
      · exact h
    obtain ⟨q₀, ⟨hqQ, hqS⟩, hqproj⟩ := exists_oddQuad_proj_eq_of_adj hm2 hrc hadj
    obtain ⟨u₀, v₀, hpair⟩ : ∃ u₀ v₀ : ℤ, oddLift r c = (u₀, v₀) := ⟨_, _, rfl⟩
    rw [hpair] at hqQ; dsimp only at hqQ
    have hother : ∀ q ∈ oddQuad u₀ v₀ ∩ stripSet n, q ≠ q₀ →
        proj n m q ∈ coverSet n m L := by
      intro q hq hne; by_contra hnotin
      have hadj_q := adj_proj_of_mem_oddQuad hm2 hrc (by rwa [hpair])
      exact hne (proj_injOn_oddQuad hm2 u₀ v₀ hq ⟨hqQ, hqS⟩ (hqproj ▸ huniq _ hadj_q hnotin))
    have hd : u₀ - v₀ = r.val := by
      have h := (oddLift_diff_sum hrc).1; rw [hpair] at h; exact h
    have hq_box : ∃ (i : Fin L.length) (k : ℤ), q₀ ∈ (L[i].shift k m).pts := by
      by_cases hr0 : r.val = 0
      · have hT₀ : ∀ p ∈ ({(u₀, v₀), (u₀ + 1, v₀), (u₀ + 1, v₀ + 1)} : Set (ℤ × ℤ)),
            p ∈ oddQuad u₀ v₀ ∩ stripSet n := fun p hp ↦ by
          rcases hp with rfl | rfl | rfl <;>
            exact ⟨by simp [oddQuad], by change 0 ≤ _ ∧ _ < (n : ℤ); omega⟩
        have hq3 : q₀ ∈ ({(u₀, v₀), (u₀ + 1, v₀), (u₀ + 1, v₀ + 1)} : Set (ℤ × ℤ)) := by
          rcases hqQ with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exfalso; rw [h] at hqS; simp only [stripSet, Set.mem_ofPred_eq] at hqS; omega
          · exact Or.inr (Or.inr h)
        exact mem_box_of_tri_cover hm L hfree hq3 (by simp) (by simp) (by simp)
          (fun _ _ hp₁ hp₂ ↦ touch_top_pair (by omega) hp₁ hp₂)
          (fun _ hp hne ↦ ⟨hother _ (hT₀ _ hp) hne, (hT₀ _ hp).2⟩)
          (fun B _ _ hp₁ hp₂ hne h1 h2 ↦ B.closed_top_Q u₀ v₀ (by omega) hp₁ hp₂ hq3 hne h1 h2)
      · by_cases hrn : r.val + 1 = n
        · have hT₁ : ∀ p ∈ ({(u₀, v₀), (u₀, v₀ + 1), (u₀ + 1, v₀ + 1)} : Set (ℤ × ℤ)),
              p ∈ oddQuad u₀ v₀ ∩ stripSet n := fun p hp ↦ by
            rcases hp with rfl | rfl | rfl <;>
              exact ⟨by simp [oddQuad], by change 0 ≤ _ ∧ _ < (n : ℤ); omega⟩
          have hq3 : q₀ ∈ ({(u₀, v₀), (u₀, v₀ + 1), (u₀ + 1, v₀ + 1)} : Set (ℤ × ℤ)) := by
            rcases hqQ with h | h | h | h
            · exact Or.inl h
            · exfalso; rw [h] at hqS; simp only [stripSet, Set.mem_ofPred_eq] at hqS; omega
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          exact mem_box_of_tri_cover hm L hfree hq3 (by simp) (by simp) (by simp)
            (fun _ _ hp₁ hp₂ ↦ touch_bot_pair (by omega) hp₁ hp₂)
            (fun _ hp hne ↦ ⟨hother _ (hT₁ _ hp) hne, (hT₁ _ hp).2⟩)
            (fun B _ _ hp₁ hp₂ hne h1 h2 ↦ B.closed_bot_Q u₀ v₀ (by omega) hp₁ hp₂ hq3 hne h1 h2)
        · have hQ_sub : oddQuad u₀ v₀ ⊆ stripSet n := fun p hp ↦ by
            rcases hp with rfl | rfl | rfl | rfl <;> change 0 ≤ _ ∧ _ < (n : ℤ) <;> omega
          have path_work : ∀ p₁ p₂ p₃ : ℤ × ℤ,
              p₁ ∈ oddQuad u₀ v₀ → p₂ ∈ oddQuad u₀ v₀ → p₃ ∈ oddQuad u₀ v₀ →
              p₁ ≠ q₀ → p₂ ≠ q₀ → p₃ ≠ q₀ →
              Touch n {p₁} {p₂} → Touch n {p₂} {p₃} →
              (∀ p ∈ oddQuad u₀ v₀, p ≠ q₀ → p = p₁ ∨ p = p₂ ∨ p = p₃) →
              ∃ (i : Fin L.length) (k : ℤ), q₀ ∈ (L[i].shift k m).pts := by
            intro p₁ p₂ p₃ hp₁ hp₂ hp₃ h1q h2q h3q ht12 ht23 hcov3
            obtain ⟨i₁, k₁, h1⟩ := (mem_coverSet_shift_iff L (hQ_sub hp₁)).mp
              (hother p₁ ⟨hp₁, hQ_sub hp₁⟩ h1q)
            obtain ⟨i₂, k₂, h2⟩ := (mem_coverSet_shift_iff L (hQ_sub hp₂)).mp
              (hother p₂ ⟨hp₂, hQ_sub hp₂⟩ h2q)
            obtain ⟨i₃, k₃, h3⟩ := (mem_coverSet_shift_iff L (hQ_sub hp₃)).mp
              (hother p₃ ⟨hp₃, hQ_sub hp₃⟩ h3q)
            obtain ⟨rfl, rfl⟩ := same_box_of_touch_point hm L hfree h1 h2 ht12
            obtain ⟨rfl, rfl⟩ := same_box_of_touch_point hm L hfree h2 h3 ht23
            refine ⟨i₁, k₁, (L[i₁].shift k₁ m).closed_mid_Q u₀ v₀ (by omega) (by omega) hqQ ?_⟩
            intro p hp hne; rcases hcov3 p hp hne with rfl | rfl | rfl <;> assumption
          rcases hqQ with h | h | h | h
          · refine path_work (u₀ + 1, v₀) (u₀ + 1, v₀ + 1) (u₀, v₀ + 1) (by simp [oddQuad])
              (by simp [oddQuad]) (by simp [oddQuad]) (by rw [h]; simp) (by rw [h]; simp)
              (by rw [h]; simp) ⟨_, rfl, _, rfl, Or.inl (by omega)⟩
              ⟨_, rfl, _, rfl, Or.inl (by omega)⟩ (fun p hp hne ↦ by
                rcases hp with rfl | rfl | rfl | rfl <;>
                  first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
                    exact Or.inr (Or.inr rfl) | exact absurd h.symm hne)
          · refine path_work (u₀, v₀) (u₀, v₀ + 1) (u₀ + 1, v₀ + 1) (by simp [oddQuad])
              (by simp [oddQuad]) (by simp [oddQuad]) (by rw [h]; simp) (by rw [h]; simp)
              (by rw [h]; simp) ⟨_, rfl, _, rfl, Or.inl (by omega)⟩
              ⟨_, rfl, _, rfl, Or.inl (by omega)⟩ (fun p hp hne ↦ by
                rcases hp with rfl | rfl | rfl | rfl <;>
                  first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
                    exact Or.inr (Or.inr rfl) | exact absurd h.symm hne)
          · refine path_work (u₀, v₀) (u₀ + 1, v₀) (u₀ + 1, v₀ + 1) (by simp [oddQuad])
              (by simp [oddQuad]) (by simp [oddQuad]) (by rw [h]; simp) (by rw [h]; simp)
              (by rw [h]; simp) ⟨_, rfl, _, rfl, Or.inl (by omega)⟩
              ⟨_, rfl, _, rfl, Or.inl (by omega)⟩ (fun p hp hne ↦ by
                rcases hp with rfl | rfl | rfl | rfl <;>
                  first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
                    exact Or.inr (Or.inr rfl) | exact absurd h.symm hne)
          · refine path_work (u₀ + 1, v₀) (u₀, v₀) (u₀, v₀ + 1) (by simp [oddQuad])
              (by simp [oddQuad]) (by simp [oddQuad]) (by rw [h]; simp) (by rw [h]; simp)
              (by rw [h]; simp) ⟨_, rfl, _, rfl, Or.inl (by omega)⟩
              ⟨_, rfl, _, rfl, Or.inl (by omega)⟩ (fun p hp hne ↦ by
                rcases hp with rfl | rfl | rfl | rfl <;>
                  first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
                    exact Or.inr (Or.inr rfl) | exact absurd h.symm hne)
    obtain ⟨i, k, hi⟩ := hq_box
    exact absurd (hqproj ▸ (mem_coverSet_shift_iff L hqS).mpr ⟨i, k, hi⟩) hvW

private lemma exists_closed_coverSet_of_even {n m : ℕ} [NeZero n] [NeZero (2 * m)]
    (hn : 2 ≤ n) (hm : n ≤ m) {T : Set (Fin n × Fin (2 * m))} (hT : T ⊆ cylinderEvenPart n m)
    (hcard : T.ncard < n) :
    ∃ L : List (StripBox n),
      (T.Nonempty → L ≠ []) ∧
      (L.map StripBox.weight).sum ≤ T.ncard ∧
      (pathGraph n □ cycleGraph (2 * m)).starClosure T ⊆ coverSet n m L := by
  classical
  let l : List (Fin n × Fin (2 * m)) := (Set.toFinite T).toFinset.toList
  have hl_mem : ∀ x, x ∈ l ↔ x ∈ T := fun x ↦ by simp [l]
  have hl_len : l.length = T.ncard := by
    rw [Finset.length_toList, Set.ncard_eq_toFinset_card T (Set.toFinite T)]
  let mkBox : ∀ x : Fin n × Fin (2 * m), x ∈ cylinderEvenPart n m → StripBox n := fun x _ ↦
    let u := (lift x.1 x.2).1; let v := (lift x.1 x.2).2
    if h0 : u - v = 0 then .top v v le_rfl (by omega)
    else if hn1 : u - v = (n : ℤ) - 1 then .bot v v le_rfl (by omega)
    else .rect u u v v le_rfl le_rfl
      (by have hs := lift_mem_stripSet (r := x.1) (c := x.2)
          simp only [stripSet, Set.mem_ofPred_eq] at hs; omega)
      (by have hs := lift_mem_stripSet (r := x.1) (c := x.2)
          simp only [stripSet, Set.mem_ofPred_eq] at hs; omega)
  have hmkBox_wt : ∀ x hx, (mkBox x hx).weight = 1 := by
    intro x hx; dsimp [mkBox]; split_ifs <;> simp [StripBox.weight]
  have hmkBox_proj : ∀ x hx, ∃ p ∈ (mkBox x hx).pts, proj n m p = x := by
    intro x hx; refine ⟨lift x.1 x.2, ?_, proj_lift hx⟩
    dsimp [mkBox]; split_ifs with h0 hn1 <;> simp only [StripBox.pts, Set.mem_ofPred_eq] <;> omega
  let L₀ : List (StripBox n) :=
    (List.finRange l.length).map fun i : Fin l.length ↦
      mkBox l[i.val] (hT ((hl_mem _).mp (List.getElem_mem i.isLt)))
  have hL₀_sum : (L₀.map StripBox.weight).sum = T.ncard := by
    have hones : L₀.map StripBox.weight = List.replicate l.length 1 := by
      apply List.ext_getElem
      · simp [L₀]
      · intro i hi1 hi2; simp [L₀, hmkBox_wt]
    rw [hones, List.sum_replicate, smul_eq_mul, mul_one, hl_len]
  have hT_cov : T ⊆ coverSet n m L₀ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hl_mem x).mpr hx)
    obtain ⟨p, hp, hpx⟩ := hmkBox_proj l[i] (hT hx)
    refine ⟨mkBox l[i] (hT hx), ?_, p, hp, hpx⟩
    exact List.mem_map.mpr ⟨(⟨i, hi⟩ : Fin l.length), List.mem_finRange _, rfl⟩
  have hL₀_ne : T.Nonempty → L₀ ≠ [] := by
    rintro ⟨x, hx⟩ hnil; obtain ⟨B, hB, _⟩ := hT_cov hx; simp [hnil] at hB
  obtain ⟨L, hne, hsum, hcov, hfree⟩ :=
    reduceBoxes (n := n) (m := m) L₀.length L₀ le_rfl (hL₀_sum ▸ hcard)
  have hsum_le : (L.map StripBox.weight).sum ≤ T.ncard := hsum.trans_eq hL₀_sum
  have hstep : (pathGraph n □ cycleGraph (2 * m)).starForcingStep (coverSet n m L) ⊆
      coverSet n m L :=
    coverSet_starForcingStep_subset hn hm L hfree
  exact ⟨L, fun hTne ↦ hne (hL₀_ne hTne), hsum_le,
    starClosure_subset_of_starForcingStep_subset (hT_cov.trans hcov) hstep⟩

private lemma ncard_image_coverSet_le {n m : ℕ} [NeZero n] [NeZero (2 * m)] {α : Type*}
    (f : Fin n × Fin (2 * m) → α) (w : StripBox n → ℕ)
    (hw : ∀ B : StripBox n, (f '' (proj n m '' B.pts)).ncard ≤ w B)
    (L : List (StripBox n)) : (f '' coverSet n m L).ncard ≤ (L.map w).sum := by
  induction L with
  | nil =>
    have : coverSet n m [] = ∅ := by ext x; simp [coverSet]
    simp [this]
  | cons B rest ih =>
    have heq : f '' coverSet n m (B :: rest) =
        (f '' (proj n m '' B.pts)) ∪ (f '' coverSet n m rest) := by
      ext y; simp only [Set.mem_image, Set.mem_union, coverSet, Set.mem_ofPred_eq, List.mem_cons]
      exact ⟨fun ⟨x, ⟨B', hB', p, hp, hpx⟩, hxy⟩ ↦
        hB'.elim (fun h ↦ Or.inl ⟨x, ⟨p, h ▸ hp, hpx⟩, hxy⟩)
          (fun h ↦ Or.inr ⟨x, ⟨B', h, p, hp, hpx⟩, hxy⟩),
        fun h ↦ h.elim (fun ⟨x, ⟨p, hp, hpx⟩, hxy⟩ ↦ ⟨x, ⟨B, Or.inl rfl, p, hp, hpx⟩, hxy⟩)
          (fun ⟨x, ⟨B', hB', p, hp, hpx⟩, hxy⟩ ↦ ⟨x, ⟨B', Or.inr hB', p, hp, hpx⟩, hxy⟩)⟩
    rw [heq, List.map_cons, List.sum_cons]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hw B) ih)

private lemma ncard_coverSet_le {n m : ℕ} [NeZero n] [NeZero (2 * m)] (L : List (StripBox n)) :
    (coverSet n m L).ncard ≤ (L.map fun B ↦ B.weight * (B.weight + 1) / 2).sum := by
  simpa using ncard_image_coverSet_le id (fun B ↦ B.weight * (B.weight + 1) / 2)
    (fun B ↦ by simpa using B.proj_ncard_le) L

private lemma ncard_fst_coverSet_le {n m : ℕ} [NeZero n] [NeZero (2 * m)]
    (L : List (StripBox n)) :
    (Prod.fst '' coverSet n m L).ncard ≤ (L.map StripBox.weight).sum :=
  ncard_image_coverSet_le Prod.fst StripBox.weight (fun B ↦ B.rows_ncard_le) L

private lemma ncard_snd_coverSet_le {n m : ℕ} [NeZero n] [NeZero (2 * m)]
    (L : List (StripBox n)) :
    (Prod.snd '' coverSet n m L).ncard ≤ (L.map fun B ↦ 2 * B.weight - 1).sum :=
  ncard_image_coverSet_le Prod.snd (fun B ↦ 2 * B.weight - 1) (fun B ↦ B.cols_ncard_le) L

private lemma sum_tri_le_tri_sum : ∀ L : List ℕ,
    (L.map fun w ↦ w * (w + 1) / 2).sum ≤ L.sum * (L.sum + 1) / 2
  | [] => by simp
  | w :: rest => by
    have ih := sum_tri_le_tri_sum rest
    simp only [List.map_cons, List.sum_cons]
    have hw : 2 * (w * (w + 1) / 2) ≤ w * (w + 1) := Nat.mul_div_le _ 2
    have hs : 2 * (rest.sum * (rest.sum + 1) / 2) ≤ rest.sum * (rest.sum + 1) :=
      Nat.mul_div_le _ 2
    have hq : (w + rest.sum) * (w + rest.sum + 1) =
        w * (w + 1) + rest.sum * (rest.sum + 1) + 2 * (w * rest.sum) := by ring
    refine le_trans (Nat.add_le_add_left ih _) ((Nat.le_div_iff_mul_le (by decide)).mpr ?_)
    omega

private lemma sum_two_mul_sub_one_le {n : ℕ} :
    ∀ L : List (StripBox n), L ≠ [] →
      (L.map fun B ↦ 2 * B.weight - 1).sum ≤ 2 * (L.map StripBox.weight).sum - 1
  | [], h => absurd rfl h
  | [B], _ => by simp
  | B₁ :: B₂ :: rest, _ => by
    have ih := sum_two_mul_sub_one_le (B₂ :: rest) (List.cons_ne_nil _ _)
    have hw1 : 1 ≤ B₁.weight := B₁.one_le_weight
    have hw2 : 1 ≤ B₂.weight := B₂.one_le_weight
    simp only [List.map_cons, List.sum_cons] at ih ⊢; omega

end StripBoxMachinery

/-! ### 3. Sharp Cylindrical-Grid Star-Closure Bounds -/

section MainBounds

private lemma starClosure_boxProd_ncard_le_of_even {n m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m)
    {T : Set (Fin n × Fin (2 * m))} (hT : T ⊆ cylinderEvenPart n m) (hcard : T.ncard < n) :
    ((pathGraph n □ cycleGraph (2 * m)).starClosure T).ncard ≤ T.ncard * (T.ncard + 1) / 2 := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨L, _, hsum, hsub⟩ := exists_closed_coverSet_of_even hn hm hT hcard
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((ncard_coverSet_le L).trans ?_)
  have htri := sum_tri_le_tri_sum (L.map StripBox.weight)
  rw [List.map_map] at htri
  exact htri.trans (Nat.div_le_div_right (Nat.mul_le_mul hsum (Nat.succ_le_succ hsum)))

private lemma starClosure_boxProd_rows_le_of_even {n m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m)
    {T : Set (Fin n × Fin (2 * m))} (hT : T ⊆ cylinderEvenPart n m) (hcard : T.ncard < n) :
    (Prod.fst '' (pathGraph n □ cycleGraph (2 * m)).starClosure T).ncard ≤ T.ncard := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨L, _, hsum, hsub⟩ := exists_closed_coverSet_of_even hn hm hT hcard
  exact (Set.ncard_le_ncard (Set.image_mono hsub) (Set.toFinite _)).trans
    ((ncard_fst_coverSet_le L).trans hsum)

private lemma starClosure_boxProd_cols_le_of_even {n m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m)
    {T : Set (Fin n × Fin (2 * m))} (hT : T ⊆ cylinderEvenPart n m) (hcard : T.ncard < n)
    (hTne : T.Nonempty) :
    (Prod.snd '' (pathGraph n □ cycleGraph (2 * m)).starClosure T).ncard ≤ 2 * T.ncard - 1 := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨L, hne, hsum, hsub⟩ := exists_closed_coverSet_of_even hn hm hT hcard
  refine (Set.ncard_le_ncard (Set.image_mono hsub) (Set.toFinite _)).trans ?_
  refine (ncard_snd_coverSet_le L).trans ((sum_two_mul_sub_one_le L (hne hTne)).trans ?_)
  omega

/-- **Triangular star-closure cardinality bound on cylindrical grids**: if `2 ≤ n ≤ m` and `T` is
a monochromatic subset of `pathGraph n □ cycleGraph (2 * m)` with `T.ncard < n`, then
`((pathGraph n □ cycleGraph (2 * m)).starClosure T).ncard ≤ T.ncard * (T.ncard + 1) / 2`. -/
theorem starClosure_boxProd_pathGraph_cycleGraph_ncard_le {n m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m)
    {T : Set (Fin n × Fin (2 * m))}
    (hT : T ⊆ cylinderEvenPart n m ∨ T ⊆ cylinderOddPart n m)
    (hcard : T.ncard < n) :
    ((pathGraph n □ cycleGraph (2 * m)).starClosure T).ncard ≤ T.ncard * (T.ncard + 1) / 2 := by
  rcases hT with heven | hodd
  · exact starClosure_boxProd_ncard_le_of_even hn hm heven hcard
  · let e := cylinderShiftIso n m
    have heven : e '' T ⊆ cylinderEvenPart n m :=
      (Set.image_mono hodd).trans_eq (cylinderShiftIso_image_cylinderOddPart n m)
    have hcard' : (e '' T).ncard < n := by rwa [Set.ncard_image_of_injective T e.injective]
    have hmain := starClosure_boxProd_ncard_le_of_even hn hm heven hcard'
    rwa [← e.image_starClosure T, Set.ncard_image_of_injective _ e.injective,
      Set.ncard_image_of_injective T e.injective] at hmain

/-- **Bilinear star-closure cardinality bound on cylindrical grids**: under `2 ≤ n ≤ m`, a
monochromatic subset `T` with `T.ncard < n` satisfies
`((pathGraph n □ cycleGraph (2 * m)).starClosure T).ncard ≤ n * T.ncard`. -/
theorem starClosure_boxProd_pathGraph_cycleGraph_ncard_le_mul {n m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m)
    {T : Set (Fin n × Fin (2 * m))}
    (hT : T ⊆ cylinderEvenPart n m ∨ T ⊆ cylinderOddPart n m)
    (hcard : T.ncard < n) :
    ((pathGraph n □ cycleGraph (2 * m)).starClosure T).ncard ≤ n * T.ncard := by
  refine (starClosure_boxProd_pathGraph_cycleGraph_ncard_le hn hm hT hcard).trans ?_
  have h1 : T.ncard * (T.ncard + 1) ≤ T.ncard * n := Nat.mul_le_mul_left _ hcard
  exact (Nat.div_le_div_right h1).trans ((Nat.div_le_self _ _).trans (by rw [Nat.mul_comm]))

/-- **Row-projection bound on cylindrical grids**: if `2 ≤ n ≤ m` and `T` is a monochromatic
subset of `pathGraph n □ cycleGraph (2 * m)` with `T.ncard < n`, then the star closure of `T`
occupies at most `T.ncard` rows. -/
theorem starClosure_boxProd_pathGraph_cycleGraph_rows_le {n m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m)
    {T : Set (Fin n × Fin (2 * m))}
    (hT : T ⊆ cylinderEvenPart n m ∨ T ⊆ cylinderOddPart n m)
    (hcard : T.ncard < n) :
    (Prod.fst '' (pathGraph n □ cycleGraph (2 * m)).starClosure T).ncard ≤ T.ncard := by
  rcases hT with heven | hodd
  · exact starClosure_boxProd_rows_le_of_even hn hm heven hcard
  · have : NeZero (2 * m) := ⟨by omega⟩
    let e := cylinderShiftIso n m
    have heven : e '' T ⊆ cylinderEvenPart n m :=
      (Set.image_mono hodd).trans_eq (cylinderShiftIso_image_cylinderOddPart n m)
    have hcard' : (e '' T).ncard < n := by rwa [Set.ncard_image_of_injective T e.injective]
    have hmain := starClosure_boxProd_rows_le_of_even hn hm heven hcard'
    rw [← e.image_starClosure T, Set.ncard_image_of_injective T e.injective] at hmain
    have hfst : Prod.fst '' (e '' (pathGraph n □ cycleGraph (2 * m)).starClosure T) =
        Prod.fst '' (pathGraph n □ cycleGraph (2 * m)).starClosure T := by
      ext r; simp [e, cylinderShiftIso_apply]
    rwa [hfst] at hmain

/-- **Sharp column-projection bound on cylindrical grids**: if `2 ≤ n ≤ m` and `T` is a
nonempty monochromatic subset of `pathGraph n □ cycleGraph (2 * m)` with `T.ncard < n`, then the
star closure of `T` occupies at most `2 * T.ncard - 1` columns. -/
theorem starClosure_boxProd_pathGraph_cycleGraph_cols_le {n m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m)
    {T : Set (Fin n × Fin (2 * m))}
    (hT : T ⊆ cylinderEvenPart n m ∨ T ⊆ cylinderOddPart n m)
    (hcard : T.ncard < n) (hTne : T.Nonempty) :
    (Prod.snd '' (pathGraph n □ cycleGraph (2 * m)).starClosure T).ncard ≤ 2 * T.ncard - 1 := by
  rcases hT with heven | hodd
  · exact starClosure_boxProd_cols_le_of_even hn hm heven hcard hTne
  · have : NeZero (2 * m) := ⟨by omega⟩
    let e := cylinderShiftIso n m
    have heven : e '' T ⊆ cylinderEvenPart n m :=
      (Set.image_mono hodd).trans_eq (cylinderShiftIso_image_cylinderOddPart n m)
    have hcard' : (e '' T).ncard < n := by rwa [Set.ncard_image_of_injective T e.injective]
    have hmain := starClosure_boxProd_cols_le_of_even hn hm heven hcard' (hTne.image e)
    rw [← e.image_starClosure T, Set.ncard_image_of_injective T e.injective] at hmain
    have hsnd : Prod.snd '' (e '' (pathGraph n □ cycleGraph (2 * m)).starClosure T) =
        (fun c : Fin (2 * m) ↦ c + 1) ''
          (Prod.snd '' (pathGraph n □ cycleGraph (2 * m)).starClosure T) := by
      ext c; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.2, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨c', ⟨x, hx, rfl⟩, rfl⟩; exact ⟨e x, ⟨x, hx, rfl⟩, rfl⟩
    rwa [hsnd, Set.ncard_image_of_injective _ (add_left_injective 1)] at hmain

end MainBounds

/-! ### 4. Tightness and Column-Bound Counterexample on `P₃ □ C₆` -/

section Witnesses

/-- Exact star closure of `{((0 : Fin 3), (0 : Fin 6)), (0, 2)}` in `pathGraph 3 □ cycleGraph 6`,
witnessing tightness of `SimpleGraph.starClosure_boxProd_pathGraph_cycleGraph_ncard_le`
(`3 = 2 * 3 / 2`) and `SimpleGraph.starClosure_boxProd_pathGraph_cycleGraph_cols_le`
(`3 = 2 * 2 - 1`). -/
theorem starClosure_pathGraph_three_cycleGraph_six_eq :
    (pathGraph 3 □ cycleGraph 6).starClosure {((0 : Fin 3), (0 : Fin 6)), (0, 2)} =
      {((0 : Fin 3), (0 : Fin 6)), (0, 2), (1, 1)} := by
  let G := pathGraph 3 □ cycleGraph 6
  let : DecidableRel G.Adj := fun x y ↦ decidable_of_iff' _ boxProd_adj
  let T : Set (Fin 3 × Fin 6) := {(0, 0), (0, 2)}
  let C : Set (Fin 3 × Fin 6) := {(0, 0), (0, 2), (1, 1)}
  have h11 : G.StarForces T (0, 1) (1, 1) := by
    rw [starForces_iff]
    refine ⟨by simp [T], by decide, fun w hw hwT ↦ ?_⟩
    have hdec : ∀ w : Fin 3 × Fin 6, G.Adj (0, 1) w →
        ¬ (w = (0, 0) ∨ w = (0, 2)) → w = (1, 1) := by decide
    exact hdec w hw (by simpa [T] using hwT)
  refine Set.Subset.antisymm ?_ ?_
  · have hsub : T ⊆ C := by
      intro x hx; simp only [T, C, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl <;> simp
    have hstep : G.starForcingStep C ⊆ C := by
      intro v hv; rw [mem_starForcingStep] at hv
      rcases hv with hvC | ⟨u, hu⟩
      · exact hvC
      · rw [starForces_iff] at hu
        let Cfin : Finset (Fin 3 × Fin 6) := {(0, 0), (0, 2), (1, 1)}
        have hdec : ∀ u : Fin 3 × Fin 6,
            (Finset.univ.filter fun w ↦ G.Adj u w ∧ w ∉ Cfin).card ≠ 1 := by decide
        have hfilt : Finset.univ.filter (fun w ↦ G.Adj u w ∧ w ∉ Cfin) = {v} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Cfin, Finset.mem_insert]
          have hC : ∀ x : Fin 3 × Fin 6,
              x ∈ C ↔ x = (0, 0) ∨ x = (0, 2) ∨ x = (1, 1) := fun _ ↦ Iff.rfl
          exact ⟨fun ⟨hw, hwC⟩ ↦ hu.2.2 w hw (fun hm ↦ hwC ((hC w).mp hm)),
            fun h ↦ h ▸ ⟨hu.2.1, fun hm ↦ hu.1 ((hC v).mpr hm)⟩⟩
        exact absurd (by rw [hfilt, Finset.card_singleton]) (hdec u)
    exact starClosure_subset_of_starForcingStep_subset hsub hstep
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact G.subset_starClosure T (by simp [T])
    · exact G.subset_starClosure T (by simp [T])
    · exact G.starForcingStep_subset_starClosure T
        ((mem_starForcingStep G T _).mpr (Or.inr ⟨(0, 1), h11⟩))

/-- Column projection of the star closure of `{((0 : Fin 3), (0 : Fin 6)), (0, 2)}` in
`pathGraph 3 □ cycleGraph 6` equals `{0, 1, 2}`. -/
theorem snd_image_starClosure_pathGraph_three_cycleGraph_six :
    Prod.snd '' (pathGraph 3 □ cycleGraph 6).starClosure {((0 : Fin 3), (0 : Fin 6)), (0, 2)} =
      {(0 : Fin 6), 1, 2} := by
  rw [starClosure_pathGraph_three_cycleGraph_six_eq]
  ext c; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.exists]
  constructor
  · rintro ⟨r, c', (h | h | h), rfl⟩ <;> obtain ⟨_, rfl⟩ := Prod.ext_iff.mp h <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 0, Or.inl rfl, rfl⟩
    · exact ⟨1, 1, Or.inr (Or.inr rfl), rfl⟩
    · exact ⟨0, 2, Or.inr (Or.inl rfl), rfl⟩

/-- Positive tightness witness on `pathGraph 3 □ cycleGraph 6`: starting from
`T = {(0, 0), (0, 2)}` of cardinality `2 < 3`, the star closure has cardinality
`3 = 2 * (2 + 1) / 2`. -/
theorem starClosure_pathGraph_three_cycleGraph_six_ncard :
    ((pathGraph 3 □ cycleGraph 6).starClosure {((0 : Fin 3), (0 : Fin 6)), (0, 2)}).ncard = 3 := by
  rw [starClosure_pathGraph_three_cycleGraph_six_eq]
  have h1 : ((1 : Fin 3), (1 : Fin 6)) ∉ ({((0 : Fin 3), (0 : Fin 6)), (0, 2)} :
      Set (Fin 3 × Fin 6)) := by decide
  have h2 : ((0 : Fin 3), (0 : Fin 6)) ∉ ({((0 : Fin 3), (2 : Fin 6))} :
      Set (Fin 3 × Fin 6)) := by decide
  have hcard : ({((0 : Fin 3), (0 : Fin 6)), (0, 2), (1, 1)} : Set (Fin 3 × Fin 6)) =
      insert ((1 : Fin 3), (1 : Fin 6)) (insert (0, 0) {(0, 2)}) := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [hcard, Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2, Set.ncard_singleton]

/-- Counterexample refuting the un-repaired column bound
`(Prod.snd '' starClosure T).ncard ≤ T.ncard` on `pathGraph 3 □ cycleGraph 6`:
`T = {(0, 0), (0, 2)} ⊆ cylinderEvenPart 3 3` has `T.ncard = 2 < 3`, yet
`(Prod.snd '' (pathGraph 3 □ cycleGraph 6).starClosure T).ncard = 3`. -/
theorem not_cols_card_le_of_starClosure_pathGraph_three_cycleGraph_six :
    let T : Set (Fin 3 × Fin 6) := {((0 : Fin 3), (0 : Fin 6)), (0, 2)}
    T ⊆ cylinderEvenPart 3 3 ∧ T.ncard = 2 ∧
      (Prod.snd '' (pathGraph 3 □ cycleGraph 6).starClosure T).ncard = 3 ∧
      ¬ (Prod.snd '' (pathGraph 3 □ cycleGraph 6).starClosure T).ncard ≤ T.ncard := by
  let T : Set (Fin 3 × Fin 6) := {(0, 0), (0, 2)}
  have heven : T ⊆ cylinderEvenPart 3 3 := by
    intro p hp; simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> rw [mem_cylinderEvenPart] <;> decide
  have hTcard : T.ncard = 2 := by
    have hne : ((0 : Fin 3), (0 : Fin 6)) ∉ ({((0 : Fin 3), (2 : Fin 6))} :
        Set (Fin 3 × Fin 6)) := by decide
    rw [show T = insert ((0 : Fin 3), (0 : Fin 6)) {(0, 2)} from rfl,
      Set.ncard_insert_of_notMem hne, Set.ncard_singleton]
  have hcol : (Prod.snd '' (pathGraph 3 □ cycleGraph 6).starClosure T).ncard = 3 := by
    rw [snd_image_starClosure_pathGraph_three_cycleGraph_six]
    have h0 : (0 : Fin 6) ∉ ({(1 : Fin 6), 2} : Set (Fin 6)) := by decide
    have h1 : (1 : Fin 6) ∉ ({(2 : Fin 6)} : Set (Fin 6)) := by decide
    rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1, Set.ncard_singleton]
  refine ⟨heven, hTcard, hcol, ?_⟩
  rw [hTcard, hcol]; decide

end Witnesses

end SimpleGraph
