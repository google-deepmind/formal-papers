module

public import PaperLib.Combinatorics.SimpleGraph.CyclePower
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Circular Edge-Length Vectors, the Buratti–Horak–Rosa Conjecture, and Circle Path Lengths

This module develops edge-length multiplicity vectors of walks and Hamiltonian paths on complete
graphs $K_n$ equipped with the circular metric `SimpleGraph.cycleDist`, states the open
**Buratti–Horak–Rosa conjecture** (`SimpleGraph.BurattiHorakRosaConjecture`), proves the necessary
divisibility obstruction for every Hamiltonian path, evaluates small-$n$ cases (including $n = 4$),
and proves the McKay–Peters theorem equating combinatorial edge-length realizations (OEIS A352568)
with Euclidean circle path-length realizations (OEIS A030077) when $n = 2^k$.

## Main declarations

* `SimpleGraph.cycleEdgeLength`: circular edge length on `Sym2 (Fin n)`.
* `SimpleGraph.Walk.edgeLengthCount`, `SimpleGraph.Walk.edgeLengthVec`: multiplicity of each
  circular edge length along a walk in `⊤ : SimpleGraph (Fin n)`.
* `SimpleGraph.IsRealizablePathEdgeLengths`: realizability of an edge-length vector by a
  Hamiltonian path on `K_n`.
* `SimpleGraph.IsBurattiHorakRosaAdmissible`, `SimpleGraph.BurattiHorakRosaConjecture`:
  the divisibility admissibility predicate and the Buratti–Horak–Rosa conjecture.
* `SimpleGraph.Walk.IsHamiltonian.isBurattiHorakRosaAdmissible`: every Hamiltonian path on `K_n`
  satisfies the Buratti–Horak–Rosa divisibility bounds.
* `SimpleGraph.numRealizablePathEdgeLengths`: number of realizable edge-length vectors of
  Hamiltonian paths on `K_n` (OEIS A352568), with exact evaluations for `n = 1, 2, 4`.
* `SimpleGraph.circlePathEuclideanLength`, `SimpleGraph.numRealizableEuclideanPathLengths`,
  `SimpleGraph.numRealizableEuclideanPathLengths_two_pow_eq`: Euclidean total lengths on $n$
  equally spaced points on the unit circle (OEIS A030077) and the McKay–Peters equality for
  powers of $2$ via irreducibility of $\Phi_{2^{k+1}}$.

## References

* Samuel C. Gutekunst, *Circulant TSP: Vertices of the Edge-Length Polytope and Superpolynomial
  Lower Bounds*, arXiv:2506.10758 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Circular Edge Length on `Sym2 (Fin n)` and Walk Edge-Length Counts -/

section CycleEdgeLength

/-- Circular edge length of an unordered vertex pair `e : Sym2 (Fin n)`. -/
def cycleEdgeLength (n : ℕ) (e : Sym2 (Fin n)) : ℕ :=
  e.lift ⟨fun a b ↦ cycleDist n a b, fun a b ↦ cycleDist_comm a b⟩

/-- Definitional unfolding of `SimpleGraph.cycleEdgeLength`. -/
theorem cycleEdgeLength_def (n : ℕ) (e : Sym2 (Fin n)) :
    cycleEdgeLength n e = e.lift ⟨fun a b ↦ cycleDist n a b, fun a b ↦ cycleDist_comm a b⟩ := by
  rfl

@[simp, grind =]
theorem cycleEdgeLength_mk {n : ℕ} (a b : Fin n) :
    cycleEdgeLength n s(a, b) = cycleDist n a b := by rfl

/-- Every circular edge length on `Fin n` is at most `n / 2`. -/
theorem cycleEdgeLength_le_half {n : ℕ} (e : Sym2 (Fin n)) :
    cycleEdgeLength n e ≤ n / 2 := by
  induction e using Sym2.ind with
  | mk a b => simpa using cycleDist_le_half a b

/-- Circular edge length vanishes iff the pair is a diagonal loop `s(a, a)`. -/
@[simp, grind =]
theorem cycleEdgeLength_eq_zero_iff {n : ℕ} (e : Sym2 (Fin n)) :
    cycleEdgeLength n e = 0 ↔ e.IsDiag := by
  induction e using Sym2.ind with
  | mk a b => simp [cycleDist_eq_zero_iff]

/-- Every non-diagonal pair in `Fin n` has strictly positive circular edge length. -/
theorem cycleEdgeLength_pos_of_not_isDiag {n : ℕ} {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    0 < cycleEdgeLength n e :=
  Nat.pos_of_ne_zero fun h ↦ he ((cycleEdgeLength_eq_zero_iff e).mp h)

/-- Every edge of `⊤ : SimpleGraph (Fin n)` has circular edge length in `1 .. n / 2`. -/
theorem one_le_cycleEdgeLength_of_mem_edgeSet {n : ℕ} {e : Sym2 (Fin n)}
    (he : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet) :
    1 ≤ cycleEdgeLength n e ∧ cycleEdgeLength n e ≤ n / 2 := by
  refine ⟨cycleEdgeLength_pos_of_not_isDiag ?_, cycleEdgeLength_le_half e⟩
  induction e using Sym2.ind with
  | mk a b => simpa [Sym2.mk_isDiag_iff] using he

/-- Translating both endpoints of an edge by `+ c` preserves its circular edge length. -/
@[simp]
theorem cycleEdgeLength_map_addRight {n : ℕ} (c : Fin n) (e : Sym2 (Fin n)) :
    cycleEdgeLength n (e.map (fun x ↦ x + c)) = cycleEdgeLength n e := by
  induction e using Sym2.ind with
  | mk a b => simp

/-- Divisibility invariance across an edge whose circular length is divisible by `q ∣ n`. -/
theorem mod_eq_of_dvd_cycleEdgeLength {n q : ℕ} (hq : q ∣ n) {a b : Fin n}
    (hdiv : q ∣ cycleDist n a b) : a.val % q = b.val % q := by
  by_cases hq0 : q = 0
  · subst hq0
    have hn0 : n = 0 := zero_dvd_iff.mp hq
    subst hn0; exact a.elim0
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  have hle : a ≠ b → (a - b).val + (b - a).val = n := fun hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Fin.coe_sub_iff_lt.mpr hlt
      have h2 := Fin.coe_sub_iff_le.mpr hlt.le
      omega
    · have h1 := Fin.coe_sub_iff_le.mpr hgt.le
      have h2 := Fin.coe_sub_iff_lt.mpr hgt
      omega
  rcases eq_or_ne a b with rfl | hne
  · rfl
  have hsum := hle hne
  have hq_sub : q ∣ (b - a).val := by
    rw [cycleDist_def] at hdiv
    rcases min_choice (b - a).val (a - b).val with hmin | hmin
    · rwa [hmin] at hdiv
    · rw [hmin] at hdiv
      have hsub : (b - a).val = n - (a - b).val := by omega
      rw [hsub]
      exact Nat.dvd_sub hq hdiv
  have hz : ((b - a).val : ℤ) ≡ 0 [ZMOD q] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hq_sub)
  have hba : (b.val : ℤ) - (a.val : ℤ) ≡ ((b - a).val : ℤ) [ZMOD q] := by
    rcases le_or_gt a.val b.val with hab | hab
    · have hc := Fin.coe_sub_iff_le.mpr (show a ≤ b from hab)
      rw [hc, Int.ofNat_sub hab]
    · have hc := Fin.coe_sub_iff_lt.mpr (show b < a from hab)
      rw [hc]
      have hn_dvd : (n : ℤ) ≡ 0 [ZMOD q] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hq)
      have hcast : ((n + b.val - a.val : ℕ) : ℤ) = (n : ℤ) + (b.val : ℤ) - (a.val : ℤ) := by
        omega
      rw [hcast]
      have hshift : (n : ℤ) + (b.val : ℤ) - (a.val : ℤ) ≡ (b.val : ℤ) - (a.val : ℤ) [ZMOD q] := by
        simpa using (hn_dvd.add_right (b.val : ℤ)).sub_right (a.val : ℤ)
      exact hshift.symm
  have h0 : (b.val : ℤ) - (a.val : ℤ) ≡ 0 [ZMOD q] := hba.trans hz
  have hmod : (a.val : ℤ) % q = (b.val : ℤ) % q := by
    rw [Int.ModEq, Int.zero_emod] at h0
    have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h0
    exact this.symm
  exact_mod_cast hmod

end CycleEdgeLength

namespace Walk

section EdgeLengthCount

/-- Number of edges of length `i` along a walk `p` in `⊤ : SimpleGraph (Fin n)`. -/
def edgeLengthCount {n : ℕ} {u v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk u v) (i : ℕ) : ℕ :=
  (p.edges.filter fun e ↦ cycleEdgeLength n e == i).length

/-- Definitional unfolding of `SimpleGraph.Walk.edgeLengthCount`. -/
theorem edgeLengthCount_def {n : ℕ} {u v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk u v)
    (i : ℕ) :
    p.edgeLengthCount i = (p.edges.filter fun e ↦ cycleEdgeLength n e == i).length := by rfl

@[simp, grind =]
theorem edgeLengthCount_nil {n : ℕ} (u : Fin n) (i : ℕ) :
    (Walk.nil : (⊤ : SimpleGraph (Fin n)).Walk u u).edgeLengthCount i = 0 := by rfl

@[simp, grind =]
theorem edgeLengthCount_cons {n : ℕ} {u v w : Fin n} (h : (⊤ : SimpleGraph (Fin n)).Adj u v)
    (p : (⊤ : SimpleGraph (Fin n)).Walk v w) (i : ℕ) :
    (Walk.cons h p).edgeLengthCount i =
      (if cycleDist n u v = i then 1 else 0) + p.edgeLengthCount i := by
  simp only [edgeLengthCount_def, Walk.edges_cons, List.filter_cons, cycleEdgeLength_mk,
    beq_iff_eq]
  split_ifs <;> simp [Nat.add_comm]

@[simp, grind =]
theorem edgeLengthCount_copy {n : ℕ} {u v u' v' : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) (hu : u = u') (hv : v = v') (i : ℕ) :
    (p.copy hu hv).edgeLengthCount i = p.edgeLengthCount i := by
  subst hu hv; rfl

@[simp, grind =]
theorem edgeLengthCount_append {n : ℕ} {u v w : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) (q : (⊤ : SimpleGraph (Fin n)).Walk v w) (i : ℕ) :
    (p.append q).edgeLengthCount i = p.edgeLengthCount i + q.edgeLengthCount i := by
  simp [edgeLengthCount_def, Walk.edges_append, List.filter_append]

@[simp, grind =]
theorem edgeLengthCount_reverse {n : ℕ} {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) (i : ℕ) :
    p.reverse.edgeLengthCount i = p.edgeLengthCount i := by
  induction p with
  | nil => rfl
  | @cons a b c h p ih =>
    rw [Walk.reverse_cons, edgeLengthCount_append, ih, edgeLengthCount_cons,
      edgeLengthCount_cons, edgeLengthCount_nil, add_zero, cycleDist_comm, Nat.add_comm]

@[simp, grind =]
theorem edgeLengthCount_zero {n : ℕ} {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) : p.edgeLengthCount 0 = 0 := by
  induction p with
  | nil => rfl
  | @cons a b c h p ih =>
    rw [edgeLengthCount_cons, ih, add_zero]
    simp [cycleDist_eq_zero_iff, h.ne]

theorem edgeLengthCount_eq_zero_of_half_lt {n : ℕ} {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) {i : ℕ} (hi : n / 2 < i) :
    p.edgeLengthCount i = 0 := by
  induction p with
  | nil => rfl
  | @cons a b c h p ih =>
    rw [edgeLengthCount_cons, ih, add_zero]
    have hle := cycleDist_le_half a b
    simp [show cycleDist n a b ≠ i by omega]

/-- Sum of `p.edgeLengthCount (i.val + 1)` over `i : Fin (n / 2)` equals `p.length`. -/
theorem sum_edgeLengthCount_eq_length {n : ℕ} {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    ∑ i : Fin (n / 2), p.edgeLengthCount (i.val + 1) = p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [Walk.length_cons]
    simp_rw [edgeLengthCount_cons, Finset.sum_add_distrib, ih]
    have hpos : 1 ≤ cycleDist n a b := by
      rw [Nat.succ_le_iff]
      exact Nat.pos_of_ne_zero fun hz ↦ h.ne (cycleDist_eq_zero_iff.mp hz)
    have hle : cycleDist n a b ≤ n / 2 := cycleDist_le_half a b
    let k : Fin (n / 2) := ⟨cycleDist n a b - 1, by omega⟩
    have hsum : (∑ i : Fin (n / 2), if cycleDist n a b = i.val + 1 then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single k]
      · simp [k, show cycleDist n a b - 1 + 1 = cycleDist n a b by omega]
      · intro j _ hjk
        have hj : cycleDist n a b ≠ j.val + 1 := fun heq ↦
          hjk (Fin.ext (by dsimp [k]; omega))
        simp [hj]
      · simp
    rw [hsum, Nat.add_comm 1 p.length]

/-- Translating a walk in `⊤ : SimpleGraph (Fin n)` by `+ c` preserves `edgeLengthCount`. -/
@[simp, grind =]
theorem edgeLengthCount_map_addRight {n : ℕ} [NeZero n] (c : Fin n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) (i : ℕ) :
    (p.map (SimpleGraph.Iso.completeGraph (Equiv.addRight c)).toHom).edgeLengthCount i =
      p.edgeLengthCount i := by
  induction p with
  | nil => rfl
  | @cons a b d h p ih =>
    simp only [Walk.map_cons, edgeLengthCount_cons]
    have hc : cycleDist n ((SimpleGraph.Iso.completeGraph (Equiv.addRight c)).toHom a)
        ((SimpleGraph.Iso.completeGraph (Equiv.addRight c)).toHom b) = cycleDist n a b := by
      simp [Iso.completeGraph]
    rw [hc, ih]

/-- Vector of circular edge-length multiplicities of a walk `p` in `K_n`. -/
def edgeLengthVec {n : ℕ} {u v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    Fin (n / 2) → ℕ :=
  fun i ↦ p.edgeLengthCount (i.val + 1)

/-- Definitional unfolding of `SimpleGraph.Walk.edgeLengthVec`. -/
theorem edgeLengthVec_def {n : ℕ} {u v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    p.edgeLengthVec = fun i ↦ p.edgeLengthCount (i.val + 1) := by rfl

@[simp, grind =]
theorem edgeLengthVec_apply {n : ℕ} {u v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk u v)
    (i : Fin (n / 2)) : p.edgeLengthVec i = p.edgeLengthCount (i.val + 1) := by rfl

@[simp, grind =]
theorem edgeLengthVec_reverse {n : ℕ} {u v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    p.reverse.edgeLengthVec = p.edgeLengthVec := by
  ext i; simp [edgeLengthVec_apply]

@[simp, grind =]
theorem edgeLengthVec_copy {n : ℕ} {u v u' v' : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).edgeLengthVec = p.edgeLengthVec := by
  subst hu hv; rfl

@[simp, grind =]
theorem edgeLengthVec_map_addRight {n : ℕ} [NeZero n] (c : Fin n) {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    (p.map (SimpleGraph.Iso.completeGraph (Equiv.addRight c)).toHom).edgeLengthVec =
      p.edgeLengthVec := by
  ext i; simp [edgeLengthVec_apply]

/-- The entries of `p.edgeLengthVec` sum to `p.length`. -/
theorem sum_edgeLengthVec_eq_length {n : ℕ} {u v : Fin n}
    (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    ∑ i : Fin (n / 2), p.edgeLengthVec i = p.length :=
  p.sum_edgeLengthCount_eq_length

end EdgeLengthCount

end Walk

/-! ### 2. Necessary Divisibility Bounds and the Buratti–Horak–Rosa Conjecture -/

section BurattiHorakRosa

private def walkModChanges {n : ℕ} (q : ℕ) :
    ∀ {u v : Fin n}, (⊤ : SimpleGraph (Fin n)).Walk u v → ℕ
  | _, _, Walk.nil => 0
  | a, _, Walk.cons (v := b) _ p =>
      (if a.val % q ≠ b.val % q then 1 else 0) + walkModChanges q p

private lemma card_toFinset_mod_le_walkModChanges_add_one {n : ℕ} (q : ℕ) :
    ∀ {u v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk u v),
      (p.support.map (fun x ↦ x.val % q)).toFinset.card ≤ walkModChanges q p + 1
  | a, _, Walk.nil => by simp [walkModChanges]
  | a, _, Walk.cons (v := b) _ p => by
    have ih := card_toFinset_mod_le_walkModChanges_add_one q p
    rw [Walk.support_cons, List.map_cons, List.toFinset_cons]
    by_cases hmod : a.val % q = b.val % q
    · have hmem : a.val % q ∈ (p.support.map (fun x ↦ x.val % q)).toFinset := by
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨b, Walk.start_mem_support p, hmod.symm⟩
      rw [Finset.insert_eq_of_mem hmem]
      simpa [walkModChanges, hmod] using ih
    · calc (insert (a.val % q) (p.support.map (fun x ↦ x.val % q)).toFinset).card
          ≤ (p.support.map (fun x ↦ x.val % q)).toFinset.card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (walkModChanges q p + 1) + 1 := Nat.add_le_add_right ih 1
        _ = walkModChanges q p + 2 := by omega
        _ = (if a.val % q ≠ b.val % q then 1 else 0) + walkModChanges q p + 1 := by
            simp [hmod]; omega

private lemma count_dvd_add_walkModChanges_le {n q : ℕ} (hq : q ∣ n) :
    ∀ {u v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk u v),
      (p.edges.filter fun e ↦ q ∣ cycleEdgeLength n e).length + walkModChanges q p ≤ p.length
  | _, _, Walk.nil => by simp [walkModChanges]
  | a, _, Walk.cons (v := b) _ p => by
    have ih := count_dvd_add_walkModChanges_le hq p
    rw [Walk.edges_cons, List.filter_cons, Walk.length_cons]
    simp only [cycleEdgeLength_mk, decide_eq_true_eq]
    by_cases hdiv : q ∣ cycleDist n a b
    · have hmod := mod_eq_of_dvd_cycleEdgeLength hq hdiv
      simp only [hdiv, ↓reduceIte, List.length_cons, walkModChanges, hmod, ne_eq, not_true_eq_false]
      omega
    · simp only [hdiv, ↓reduceIte, walkModChanges]
      split_ifs <;> omega

private lemma sum_edgeLengthCount_filter_eq {n : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    ∀ {u v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk u v),
      (∑ i : Fin (n / 2) with P (i.val + 1), p.edgeLengthCount (i.val + 1)) =
        (p.edges.filter fun e ↦ P (cycleEdgeLength n e)).length
  | _, _, Walk.nil => by simp
  | a, _, Walk.cons (v := b) h p => by
    have ih := sum_edgeLengthCount_filter_eq P p
    simp_rw [Walk.edgeLengthCount_cons]
    rw [Finset.sum_add_distrib, ih, Walk.edges_cons, List.filter_cons]
    have hpos : 1 ≤ cycleDist n a b := by
      rw [Nat.succ_le_iff]
      exact Nat.pos_of_ne_zero fun hz ↦ h.ne (cycleDist_eq_zero_iff.mp hz)
    have hle : cycleDist n a b ≤ n / 2 := cycleDist_le_half a b
    let k : Fin (n / 2) := ⟨cycleDist n a b - 1, by omega⟩
    have hk_val : k.val + 1 = cycleDist n a b := by dsimp [k]; omega
    by_cases hP : P (cycleDist n a b)
    · have hsum : (∑ i : Fin (n / 2) with P (i.val + 1),
          if cycleDist n a b = i.val + 1 then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single k]
        · simp [hk_val]
        · intro j _ hjk
          have hj : cycleDist n a b ≠ j.val + 1 := fun heq ↦
            hjk (Fin.ext (by dsimp [k]; omega))
          simp [hj]
        · intro hmem
          exfalso; apply hmem
          simp [Finset.mem_filter, hk_val, hP]
      simp only [cycleEdgeLength_mk, decide_eq_true_eq, hP, ↓reduceIte, List.length_cons]
      rw [hsum]; omega
    · have hsum : (∑ i : Fin (n / 2) with P (i.val + 1),
          if cycleDist n a b = i.val + 1 then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_filter] at hj
        have hjne : cycleDist n a b ≠ j.val + 1 := fun heq ↦ hP (heq ▸ hj.2)
        simp [hjne]
      simp only [cycleEdgeLength_mk, decide_eq_true_eq, hP, ↓reduceIte]
      rw [hsum, zero_add]

/-- **Divisibility bound for Hamiltonian paths**: for any Hamiltonian path `p` on `K_n` and any
positive divisor `q ∣ n`, at most `n - q` edges of `p` have circular length divisible by `q`. -/
theorem Walk.IsHamiltonian.sum_edgeLengthCount_dvd_le {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ∣ n)
    {u v : Fin n} {p : (⊤ : SimpleGraph (Fin n)).Walk u v} (hp : p.IsHamiltonian) :
    (∑ i : Fin (n / 2) with q ∣ i.val + 1, p.edgeLengthCount (i.val + 1)) ≤ n - q := by
  have hqn_le : q ≤ n := Nat.le_of_dvd (Nat.zero_lt_of_lt u.isLt) hqn
  have hsub : Finset.range q ⊆ (p.support.map (fun x : Fin n ↦ x.val % q)).toFinset := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨⟨r, by omega⟩, hp.mem_support _, ?_⟩
    simp [Nat.mod_eq_of_lt hr]
  have hcard : q ≤ (p.support.map (fun x : Fin n ↦ x.val % q)).toFinset.card := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hchg : q - 1 ≤ walkModChanges q p := by
    have h1 := hcard.trans (card_toFinset_mod_le_walkModChanges_add_one q p)
    omega
  have hlen : p.length = n - 1 := by simpa [Fintype.card_fin] using hp.length_eq
  have hsum := count_dvd_add_walkModChanges_le hqn p
  rw [sum_edgeLengthCount_filter_eq (fun m ↦ q ∣ m) p]
  omega

/-- Edge-length multiplicity vector `t : Fin (n / 2) → ℕ` is realizable by a Hamiltonian path
on the complete graph `K_n`. -/
def IsRealizablePathEdgeLengths (n : ℕ) (t : Fin (n / 2) → ℕ) : Prop :=
  ∃ (u v : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk u v),
    p.IsHamiltonian ∧ p.edgeLengthVec = t

/-- Definitional unfolding of `SimpleGraph.IsRealizablePathEdgeLengths`. -/
theorem isRealizablePathEdgeLengths_def (n : ℕ) (t : Fin (n / 2) → ℕ) :
    IsRealizablePathEdgeLengths n t =
      ∃ (u v : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk u v),
        p.IsHamiltonian ∧ p.edgeLengthVec = t := by rfl

@[simp, grind =]
theorem isRealizablePathEdgeLengths_iff (n : ℕ) (t : Fin (n / 2) → ℕ) :
    IsRealizablePathEdgeLengths n t ↔
      ∃ (u v : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk u v),
        p.IsHamiltonian ∧ p.edgeLengthVec = t := by exact Iff.rfl

/-- The **Buratti–Horak–Rosa admissibility condition** on an edge-length multiplicity vector
`t : Fin (n / 2) → ℕ`: the multiplicities sum to `n - 1`, and for every divisor `q ∣ n` with
`1 ≤ q`, the multiplicity sum over lengths divisible by `q` is at most `n - q`. -/
def IsBurattiHorakRosaAdmissible (n : ℕ) (t : Fin (n / 2) → ℕ) : Prop :=
  (∑ i : Fin (n / 2), t i) = n - 1 ∧
    ∀ q : ℕ, 1 ≤ q → q ∣ n → (∑ i : Fin (n / 2) with q ∣ i.val + 1, t i) ≤ n - q

/-- Definitional unfolding of `SimpleGraph.IsBurattiHorakRosaAdmissible`. -/
theorem isBurattiHorakRosaAdmissible_def (n : ℕ) (t : Fin (n / 2) → ℕ) :
    IsBurattiHorakRosaAdmissible n t =
      ((∑ i : Fin (n / 2), t i) = n - 1 ∧
        ∀ q : ℕ, 1 ≤ q → q ∣ n → (∑ i : Fin (n / 2) with q ∣ i.val + 1, t i) ≤ n - q) := by rfl

@[simp, grind =]
theorem isBurattiHorakRosaAdmissible_iff {n : ℕ} {t : Fin (n / 2) → ℕ} :
    IsBurattiHorakRosaAdmissible n t ↔
      (∑ i : Fin (n / 2), t i) = n - 1 ∧
        ∀ q : ℕ, 1 ≤ q → q ∣ n → (∑ i : Fin (n / 2) with q ∣ i.val + 1, t i) ≤ n - q := by
  exact Iff.rfl

/-- Every Hamiltonian path on `K_n` has a Buratti–Horak–Rosa admissible edge-length vector. -/
theorem Walk.IsHamiltonian.isBurattiHorakRosaAdmissible {n : ℕ} {u v : Fin n}
    {p : (⊤ : SimpleGraph (Fin n)).Walk u v} (hp : p.IsHamiltonian) :
    IsBurattiHorakRosaAdmissible n p.edgeLengthVec := by
  refine ⟨?_, fun q hq1 hqn ↦ hp.sum_edgeLengthCount_dvd_le hq1 hqn⟩
  rw [Walk.sum_edgeLengthVec_eq_length, hp.length_eq, Fintype.card_fin]

/-- Every realizable Hamiltonian-path edge-length vector is Buratti–Horak–Rosa admissible. -/
theorem IsRealizablePathEdgeLengths.isBurattiHorakRosaAdmissible {n : ℕ} {t : Fin (n / 2) → ℕ}
    (ht : IsRealizablePathEdgeLengths n t) : IsBurattiHorakRosaAdmissible n t := by
  obtain ⟨_, _, _, hp, rfl⟩ := ht
  exact hp.isBurattiHorakRosaAdmissible

/-- The **Buratti–Horak–Rosa Conjecture** (Buratti, Horak, and Rosa 2009): for every `n ≥ 1`,
every edge-length multiplicity vector `t : Fin (n / 2) → ℕ` satisfying the divisibility bounds
`SimpleGraph.IsBurattiHorakRosaAdmissible n t` is realized by a Hamiltonian path on `K_n`. -/
def BurattiHorakRosaConjecture : Prop :=
  ∀ (n : ℕ) (_ : 1 ≤ n) (t : Fin (n / 2) → ℕ),
    IsBurattiHorakRosaAdmissible n t → IsRealizablePathEdgeLengths n t

/-- Definitional unfolding of `SimpleGraph.BurattiHorakRosaConjecture`. -/
theorem burattiHorakRosaConjecture_def :
    BurattiHorakRosaConjecture =
      ∀ (n : ℕ) (_ : 1 ≤ n) (t : Fin (n / 2) → ℕ),
        IsBurattiHorakRosaAdmissible n t → IsRealizablePathEdgeLengths n t := by rfl

@[simp, grind =]
theorem burattiHorakRosaConjecture_iff :
    BurattiHorakRosaConjecture ↔
      ∀ (n : ℕ) (_ : 1 ≤ n) (t : Fin (n / 2) → ℕ),
        IsBurattiHorakRosaAdmissible n t → IsRealizablePathEdgeLengths n t := by exact Iff.rfl

end BurattiHorakRosa

/-! ### 3. Counting Realizable Edge-Length Vectors (OEIS A352568) and Small Cases -/

section CountingA352568

/-- Set of all edge-length multiplicity vectors realized by Hamiltonian paths on `K_n`. -/
def realizablePathEdgeLengthVecs (n : ℕ) : Set (Fin (n / 2) → ℕ) :=
  {t | IsRealizablePathEdgeLengths n t}

/-- Definitional unfolding of `SimpleGraph.realizablePathEdgeLengthVecs`. -/
theorem realizablePathEdgeLengthVecs_def (n : ℕ) :
    realizablePathEdgeLengthVecs n = {t | IsRealizablePathEdgeLengths n t} := by rfl

@[simp, grind =]
theorem mem_realizablePathEdgeLengthVecs_iff {n : ℕ} {t : Fin (n / 2) → ℕ} :
    t ∈ realizablePathEdgeLengthVecs n ↔ IsRealizablePathEdgeLengths n t := by exact Iff.rfl

/-- Number of distinct edge-length multiplicity vectors of Hamiltonian paths on `K_n`
(OEIS sequence A352568). -/
noncomputable def numRealizablePathEdgeLengths (n : ℕ) : ℕ :=
  (realizablePathEdgeLengthVecs n).ncard

/-- Definitional unfolding of `SimpleGraph.numRealizablePathEdgeLengths`. -/
theorem numRealizablePathEdgeLengths_def (n : ℕ) :
    numRealizablePathEdgeLengths n = (realizablePathEdgeLengthVecs n).ncard := by rfl

/-- The set `SimpleGraph.realizablePathEdgeLengthVecs n` is finite for every `n : ℕ`. -/
theorem finite_realizablePathEdgeLengthVecs (n : ℕ) :
    (realizablePathEdgeLengthVecs n).Finite := by
  have hsub : realizablePathEdgeLengthVecs n ⊆
      {t : Fin (n / 2) → ℕ | ∀ i, t i < n} := by
    intro t ht i
    obtain ⟨u, _, p, hp, rfl⟩ := ht
    have hsum := p.sum_edgeLengthVec_eq_length
    have hle : p.edgeLengthVec i ≤ ∑ j : Fin (n / 2), p.edgeLengthVec j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hlen : p.length = n - 1 := by simpa [Fintype.card_fin] using hp.length_eq
    have hn : 0 < n := Nat.zero_lt_of_lt u.isLt
    omega
  refine Set.Finite.subset ?_ hsub
  have hfin : (Set.range (fun f : Fin (n / 2) → Fin n ↦ fun i ↦ (f i).val)).Finite :=
    Set.finite_range _
  refine hfin.subset fun t ht ↦ ?_
  exact ⟨fun i ↦ ⟨t i, ht i⟩, rfl⟩

/-- Any injection from a finite type `α` into `realizablePathEdgeLengthVecs n` yields a lower
bound `Fintype.card α ≤ numRealizablePathEdgeLengths n`. -/
theorem card_le_numRealizablePathEdgeLengths_of_injective {n : ℕ} {α : Type*} [Fintype α]
    (f : α → Fin (n / 2) → ℕ) (hf_mem : ∀ a, f a ∈ realizablePathEdgeLengthVecs n)
    (hf_inj : Function.Injective f) :
    Fintype.card α ≤ numRealizablePathEdgeLengths n := by
  rw [numRealizablePathEdgeLengths_def]
  have himg : Set.range f ⊆ realizablePathEdgeLengthVecs n := by
    rintro _ ⟨a, rfl⟩; exact hf_mem a
  calc Fintype.card α
      = (Set.range f).ncard := by
        rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card]
    _ ≤ (realizablePathEdgeLengthVecs n).ncard :=
        Set.ncard_le_ncard himg (finite_realizablePathEdgeLengthVecs n)

/-- Non-realizability of `(0, 3)` for `n = 4` (no Hamiltonian path on `4` circular points uses
three diameter edges of length `2`). -/
theorem not_isRealizablePathEdgeLengths_four_zero_three :
    ¬ IsRealizablePathEdgeLengths 4 ![0, 3] := by
  intro h
  have hadm := h.isBurattiHorakRosaAdmissible
  have h2 := hadm.2 2 (by decide) (by decide)
  have hsum : (∑ i : Fin (4 / 2) with 2 ∣ i.val + 1, (![0, 3] : Fin 2 → ℕ) i) = 3 := by
    decide
  rw [hsum] at h2
  omega

/-- Exact count for `n = 1`: `numRealizablePathEdgeLengths 1 = 1`. -/
theorem numRealizablePathEdgeLengths_one : numRealizablePathEdgeLengths 1 = 1 := by
  have huniv : realizablePathEdgeLengthVecs 1 = {fun i : Fin (1 / 2) ↦ i.elim0} := by
    ext t
    simp only [mem_realizablePathEdgeLengthVecs_iff, isRealizablePathEdgeLengths_iff,
      Set.mem_singleton_iff]
    refine ⟨fun _ ↦ funext fun i ↦ i.elim0, fun ht ↦ ?_⟩
    subst ht
    refine ⟨0, 0, Walk.nil, Walk.IsHamiltonian.of_subsingleton, funext fun i ↦ i.elim0⟩
  rw [numRealizablePathEdgeLengths_def, huniv, Set.ncard_singleton]

/-- Exact count for `n = 2`: `numRealizablePathEdgeLengths 2 = 1`. -/
theorem numRealizablePathEdgeLengths_two : numRealizablePathEdgeLengths 2 = 1 := by
  have heq : realizablePathEdgeLengthVecs 2 = {![1]} := by
    ext t
    simp only [mem_realizablePathEdgeLengthVecs_iff, isRealizablePathEdgeLengths_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, v, p, hp, rfl⟩
      have hlen := p.sum_edgeLengthVec_eq_length
      have hl : p.length = 1 := by simpa [Fintype.card_fin] using hp.length_eq
      rw [hl] at hlen
      ext i
      fin_cases i
      simpa using hlen
    · rintro rfl
      refine ⟨(0 : Fin 2), (1 : Fin 2), Walk.cons (by decide) Walk.nil, ?_, ?_⟩
      · intro a; fin_cases a <;> decide
      · ext i; fin_cases i; decide
  rw [numRealizablePathEdgeLengths_def, heq, Set.ncard_singleton]

/-- Exact count for `n = 4`: `numRealizablePathEdgeLengths 4 = 3` (realized by `(3, 0)`,
`(2, 1)`, and `(1, 2)`, while `(0, 3)` is excluded by the `q = 2` divisibility bound). -/
theorem numRealizablePathEdgeLengths_four : numRealizablePathEdgeLengths 4 = 3 := by
  let t1 : Fin 2 → ℕ := ![3, 0]
  let t2 : Fin 2 → ℕ := ![2, 1]
  let t3 : Fin 2 → ℕ := ![1, 2]
  have h1 : t1 ∈ realizablePathEdgeLengthVecs 4 := by
    let p : (⊤ : SimpleGraph (Fin 4)).Walk 0 3 :=
      Walk.cons (by decide : (0 : Fin 4) ≠ 1)
        (Walk.cons (by decide : (1 : Fin 4) ≠ 2)
          (Walk.cons (by decide : (2 : Fin 4) ≠ 3) Walk.nil))
    refine ⟨0, 3, p, fun a ↦ by fin_cases a <;> decide, ?_⟩
    ext i; fin_cases i <;> decide
  have h2 : t2 ∈ realizablePathEdgeLengthVecs 4 := by
    let p : (⊤ : SimpleGraph (Fin 4)).Walk 0 2 :=
      Walk.cons (by decide : (0 : Fin 4) ≠ 1)
        (Walk.cons (by decide : (1 : Fin 4) ≠ 3)
          (Walk.cons (by decide : (3 : Fin 4) ≠ 2) Walk.nil))
    refine ⟨0, 2, p, fun a ↦ by fin_cases a <;> decide, ?_⟩
    ext i; fin_cases i <;> decide
  have h3 : t3 ∈ realizablePathEdgeLengthVecs 4 := by
    let p : (⊤ : SimpleGraph (Fin 4)).Walk 0 3 :=
      Walk.cons (by decide : (0 : Fin 4) ≠ 2)
        (Walk.cons (by decide : (2 : Fin 4) ≠ 1)
          (Walk.cons (by decide : (1 : Fin 4) ≠ 3) Walk.nil))
    refine ⟨0, 3, p, fun a ↦ by fin_cases a <;> decide, ?_⟩
    ext i; fin_cases i <;> decide
  have hset : realizablePathEdgeLengthVecs 4 = {t1, t2, t3} := by
    ext t
    constructor
    · intro ht
      have hadm := ht.isBurattiHorakRosaAdmissible
      have hsum : t 0 + t 1 = 3 := by
        simpa [Fin.sum_univ_two] using hadm.1
      have hdiv2 : t 1 ≤ 2 := by
        have hq := hadm.2 2 (by decide) (by decide)
        have hf : (∑ i : Fin (4 / 2) with 2 ∣ i.val + 1, t i) = t 1 := by
          rw [Finset.sum_eq_single (1 : Fin 2)]
          · simp
          · intro hmem; simp at hmem
        rw [hf] at hq
        omega
      have ht0 : t 0 = 3 ∧ t 1 = 0 ∨ t 0 = 2 ∧ t 1 = 1 ∨ t 0 = 1 ∧ t 1 = 2 := by omega
      rcases ht0 with ⟨h0, h1'⟩ | ⟨h0, h1'⟩ | ⟨h0, h1'⟩
      · left; ext i; fin_cases i <;> simp [t1, h0, h1']
      · right; left; ext i; fin_cases i <;> simp [t2, h0, h1']
      · right; right; ext i; fin_cases i <;> simp [t3, h0, h1']
    · rintro (rfl | rfl | rfl) <;> assumption
  rw [numRealizablePathEdgeLengths_def, hset]
  have h12 : t1 ≠ t2 := by intro h; have := congrFun h 0; simp [t1, t2] at this
  have h13 : t1 ≠ t3 := by intro h; have := congrFun h 0; simp [t1, t3] at this
  have h23 : t2 ≠ t3 := by intro h; have := congrFun h 0; simp [t2, t3] at this
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13]),
    Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]

end CountingA352568

/-! ### 4. Euclidean Circle Path Lengths (OEIS A030077) and McKay–Peters Theorem for `n = 2^k` -/

section EuclideanLengthsA030077

/-- Total Euclidean length of a Hamiltonian path with circular edge-length multiplicities
`t : Fin (n / 2) → ℕ` on `n` equally spaced points on the unit circle `S¹ ⊂ ℂ`. Each step of
circular distance `j = i.val + 1` has Euclidean chord length `2 * Real.sin (π * j / n)`. -/
noncomputable def circlePathEuclideanLength (n : ℕ) (t : Fin (n / 2) → ℕ) : ℝ :=
  ∑ i : Fin (n / 2), (t i : ℝ) * (2 * Real.sin (Real.pi * ((i.val + 1 : ℕ) : ℝ) / (n : ℝ)))

/-- Definitional unfolding of `SimpleGraph.circlePathEuclideanLength`. -/
theorem circlePathEuclideanLength_def (n : ℕ) (t : Fin (n / 2) → ℕ) :
    circlePathEuclideanLength n t =
      ∑ i : Fin (n / 2),
        (t i : ℝ) * (2 * Real.sin (Real.pi * ((i.val + 1 : ℕ) : ℝ) / (n : ℝ))) := by rfl

/-- Geometric chord identity: two points `exp (2πi u / n)` and `exp (2πi v / n)` on the unit
circle in `ℂ` lie at Euclidean distance `2 * Real.sin (π * cycleDist n u v / n)`. -/
theorem norm_exp_sub_exp_eq_two_mul_sin_cycleDist {n : ℕ} [NeZero n] (u v : Fin n) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) / (n : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (v.val : ℂ) / (n : ℂ))‖ =
      2 * Real.sin (Real.pi * (cycleDist n u v : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let α : ℝ := 2 * Real.pi * (u.val : ℝ) / (n : ℝ)
  let β : ℝ := 2 * Real.pi * (v.val : ℝ) / (n : ℝ)
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) / (n : ℂ)) =
      Complex.exp ((α : ℂ) * Complex.I) := by
    congr 1; simp [α]; ring
  have h2 : Complex.exp (2 * Real.pi * Complex.I * (v.val : ℂ) / (n : ℂ)) =
      Complex.exp ((β : ℂ) * Complex.I) := by
    congr 1; simp [β]; ring
  rw [h1, h2]
  have hnorm : ‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I)‖ =
      2 * |Real.sin ((α - β) / 2)| := by
    have hdiff : Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I) =
        Complex.exp (((α + β) / 2 : ℝ) * Complex.I) *
          (Complex.exp (((α - β) / 2 : ℂ) * Complex.I) -
            Complex.exp (-(((α - β) / 2 : ℂ) * Complex.I))) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 2 <;> push_cast <;> ring
    have hsin : Complex.exp (((α - β) / 2 : ℂ) * Complex.I) -
        Complex.exp (-(((α - β) / 2 : ℂ) * Complex.I)) =
        (2 * Real.sin ((α - β) / 2) : ℝ) * Complex.I := by
      rw [Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I]
      simp [Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hdiff, hsin, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_two]
  rw [hnorm]
  have hdiff_eq : (α - β) / 2 = Real.pi * ((u.val : ℝ) - (v.val : ℝ)) / (n : ℝ) := by
    dsimp [α, β]; ring
  rw [hdiff_eq]
  have hsin_eq : |Real.sin (Real.pi * ((u.val : ℝ) - (v.val : ℝ)) / (n : ℝ))| =
      Real.sin (Real.pi * (cycleDist n u v : ℝ) / (n : ℝ)) := by
    rcases le_total u.val v.val with huv | hvu
    · have hc := Fin.coe_sub_iff_le.mpr (show u ≤ v from huv)
      have hcd : cycleDist n u v = min (v.val - u.val) (n - (v.val - u.val)) := by
        rw [cycleDist_def, hc]
        rcases eq_or_ne u v with rfl | hne
        · simp
        · have hlt : u < v := lt_of_le_of_ne huv hne
          rw [Fin.coe_sub_iff_lt.mpr hlt]
          congr 1; omega
      have hsin1 : |Real.sin (Real.pi * ((u.val : ℝ) - (v.val : ℝ)) / (n : ℝ))| =
          Real.sin (Real.pi * ((v.val - u.val : ℕ) : ℝ) / (n : ℝ)) := by
        have hneg : Real.pi * ((u.val : ℝ) - (v.val : ℝ)) / (n : ℝ) =
            -(Real.pi * ((v.val - u.val : ℕ) : ℝ) / (n : ℝ)) := by
          rw [Nat.cast_sub huv]; ring
        rw [hneg, Real.sin_neg, abs_neg, abs_of_nonneg]
        refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
        · positivity
        · rw [div_le_iff₀ hn_pos]
          have hle : ((v.val - u.val : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by omega : v.val - u.val ≤ n)
          nlinarith [Real.pi_pos]
      rw [hsin1, hcd]
      rcases min_choice (v.val - u.val) (n - (v.val - u.val)) with hmin | hmin
      · rw [hmin]
      · rw [hmin]
        have hsup : Real.pi * ((n - (v.val - u.val) : ℕ) : ℝ) / (n : ℝ) =
            Real.pi - Real.pi * ((v.val - u.val : ℕ) : ℝ) / (n : ℝ) := by
          have hle : v.val - u.val ≤ n := by omega
          rw [Nat.cast_sub hle]; field_simp
        rw [hsup, Real.sin_pi_sub]
    · rcases eq_or_ne v u with rfl | hne
      · simp
      · have hvu' : v < u := lt_of_le_of_ne hvu hne
        have hcd : cycleDist n u v = min (u.val - v.val) (n - (u.val - v.val)) := by
          rw [cycleDist_def, Fin.coe_sub_iff_le.mpr (le_of_lt hvu'), Fin.coe_sub_iff_lt.mpr hvu',
            min_comm]
          congr 1; omega
        have hsin1 : |Real.sin (Real.pi * ((u.val : ℝ) - (v.val : ℝ)) / (n : ℝ))| =
            Real.sin (Real.pi * ((u.val - v.val : ℕ) : ℝ) / (n : ℝ)) := by
          have hpos : ((u.val - v.val : ℕ) : ℝ) = (u.val : ℝ) - (v.val : ℝ) :=
            Nat.cast_sub hvu
          rw [← hpos, abs_of_nonneg]
          refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
          · positivity
          · rw [div_le_iff₀ hn_pos]
            have hle : ((u.val - v.val : ℕ) : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (by omega : u.val - v.val ≤ n)
            nlinarith [Real.pi_pos]
        rw [hsin1, hcd]
        rcases min_choice (u.val - v.val) (n - (u.val - v.val)) with hmin | hmin
        · rw [hmin]
        · rw [hmin]
          have hsup : Real.pi * ((n - (u.val - v.val) : ℕ) : ℝ) / (n : ℝ) =
              Real.pi - Real.pi * ((u.val - v.val : ℕ) : ℝ) / (n : ℝ) := by
            have hle : u.val - v.val ≤ n := by omega
            rw [Nat.cast_sub hle]; field_simp
          rw [hsup, Real.sin_pi_sub]
  rw [hsin_eq]

/-- Set of distinct Euclidean lengths of Hamiltonian paths on `n` equally spaced points on the
unit circle. -/
noncomputable def realizableEuclideanPathLengths (n : ℕ) : Set ℝ :=
  circlePathEuclideanLength n '' realizablePathEdgeLengthVecs n

/-- Definitional unfolding of `SimpleGraph.realizableEuclideanPathLengths`. -/
theorem realizableEuclideanPathLengths_def (n : ℕ) :
    realizableEuclideanPathLengths n =
      circlePathEuclideanLength n '' realizablePathEdgeLengthVecs n := by rfl

/-- Number of distinct Euclidean lengths of Hamiltonian paths on `n` equally spaced points on a
circle (OEIS sequence A030077). -/
noncomputable def numRealizableEuclideanPathLengths (n : ℕ) : ℕ :=
  (realizableEuclideanPathLengths n).ncard

/-- Definitional unfolding of `SimpleGraph.numRealizableEuclideanPathLengths`. -/
theorem numRealizableEuclideanPathLengths_def (n : ℕ) :
    numRealizableEuclideanPathLengths n = (realizableEuclideanPathLengths n).ncard := by rfl

/-- Always `numRealizableEuclideanPathLengths n ≤ numRealizablePathEdgeLengths n`
(A030077(n) ≤ A352568(n)). -/
theorem numRealizableEuclideanPathLengths_le_numRealizablePathEdgeLengths (n : ℕ) :
    numRealizableEuclideanPathLengths n ≤ numRealizablePathEdgeLengths n := by
  rw [numRealizableEuclideanPathLengths_def, realizableEuclideanPathLengths_def,
    numRealizablePathEdgeLengths_def]
  exact Set.ncard_image_le (finite_realizablePathEdgeLengthVecs n)

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma natDegree_finset_sum_lt {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    {B : ℕ} (hB : 0 < B) (hf : ∀ i ∈ s, (f i).natDegree < B) :
    (∑ i ∈ s, f i).natDegree < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha_lt := hf a (Finset.mem_insert_self a s)
    have hs_lt := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ha_lt hs_lt)

/-- **Rational linear independence of circle sine chord lengths for `n = 2^k`**: the numbers
`Real.sin (π * j / 2^k)` for `1 ≤ j ≤ 2^(k-1)` are `ℚ`-linearly independent, proved via the
irreducibility of the `2^(k+1)`-th cyclotomic polynomial `X^(2^k) + 1` over `ℚ`. -/
theorem sin_pi_div_two_pow_linearIndependent_rat (k : ℕ) (hk : 1 ≤ k) :
    LinearIndependent ℚ (fun i : Fin (2 ^ (k - 1)) ↦
      Real.sin (Real.pi * ((i.val + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) := by
  classical
  let d : ℕ := 2 ^ (k - 1)
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have h2d : 2 * d = 2 ^ k := by
    dsimp [d]
    conv_rhs => rw [hk_eq, pow_succ']
  have hd_pos : 0 < d := pow_pos (by decide) _
  have hd_lt : d < 2 ^ k := by omega
  have h2k_ne : (2 ^ (k + 1) : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 ^ (k + 1) : ℕ))
  have hζ : IsPrimitiveRoot ζ (2 ^ (k + 1)) := Complex.isPrimitiveRoot_exp (2 ^ (k + 1)) h2k_ne
  have hcyc : Polynomial.cyclotomic (2 ^ (k + 1)) ℚ =
      (Polynomial.X : Polynomial ℚ) ^ (2 ^ k) + 1 := by
    rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ, add_comm]
  have hmin : minpoly ℚ ζ = (Polynomial.X : Polynomial ℚ) ^ (2 ^ k) + 1 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ (Nat.pos_of_ne_zero h2k_ne), hcyc]
  have hζ_pow : ζ ^ (2 ^ k) = -1 := by
    have hpow := hζ.pow_eq_one
    have hsq : (ζ ^ (2 ^ k)) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ]
      simpa using hpow
    have hne : ζ ^ (2 ^ k) ≠ 1 := by
      intro heq
      have hdvd : 2 ^ (k + 1) ∣ 2 ^ k := hζ.dvd_of_pow_eq_one _ heq
      have hle : 2 ^ (k + 1) ≤ 2 ^ k := Nat.le_of_dvd (pow_pos (by decide) k) hdvd
      have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
      omega
    exact (sq_eq_one_iff.mp hsq).resolve_left hne
  have hζ_sin : ∀ j : ℕ, j ≤ 2 ^ k →
      2 * Complex.I * (Real.sin (Real.pi * (j : ℝ) / (2 ^ k : ℕ)) : ℂ) =
        ζ ^ j + ζ ^ (2 ^ k - j) := fun j hj ↦ by
    have hexp_j : ζ ^ j =
        Complex.exp ((Real.pi * (j : ℝ) / (2 ^ k : ℕ) : ℝ) * Complex.I) := by
      dsimp [ζ]
      rw [← Complex.exp_natCast_mul]
      congr 1
      push_cast
      have hpow2 : (2 : ℂ) ^ (k + 1) = 2 * (2 : ℂ) ^ k := by rw [pow_succ']
      rw [hpow2]
      field_simp
    have hζ_ne : ζ ^ j ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hsin_c : 2 * Complex.I * (Real.sin (Real.pi * (j : ℝ) / (2 ^ k : ℕ)) : ℂ) =
        ζ ^ j - (ζ ^ j)⁻¹ := by
      rw [hexp_j, ← Complex.exp_neg, Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I]
      simp [Complex.cos_neg, Complex.sin_neg]
      ring
    have hpow_add : ζ ^ j * ζ ^ (2 ^ k - j) = -1 := by
      rw [← pow_add, Nat.add_sub_of_le hj, hζ_pow]
    have hinv_eq : -(ζ ^ j)⁻¹ = ζ ^ (2 ^ k - j) := by
      apply mul_left_cancel₀ hζ_ne
      rw [mul_neg, mul_inv_cancel₀ hζ_ne, hpow_add]
    rw [hsin_c, sub_eq_add_neg, hinv_eq]
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let P : Polynomial ℚ :=
    ∑ i : Fin d, Polynomial.C (c i) *
      (Polynomial.X ^ (i.val + 1) + Polynomial.X ^ (2 ^ k - (i.val + 1)))
  have haeval : Polynomial.aeval ζ P = 0 := by
    have hsum_r : (∑ i : Fin d, (c i : ℝ) *
        Real.sin (Real.pi * ((i.val + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) = 0 := by
      simpa [Rat.smul_def] using hc
    have hsum_c : (∑ i : Fin d, (c i : ℂ) *
        (Real.sin (Real.pi * ((i.val + 1 : ℕ) : ℝ) / (2 ^ k : ℕ)) : ℂ)) = 0 := by
      have := congrArg (Complex.ofReal) hsum_r
      simpa using this
    have hmul : (2 * Complex.I) * (∑ i : Fin d, (c i : ℂ) *
        (Real.sin (Real.pi * ((i.val + 1 : ℕ) : ℝ) / (2 ^ k : ℕ)) : ℂ)) = 0 := by
      rw [hsum_c, mul_zero]
    simp only [P, map_sum, map_mul, map_add, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    calc ∑ i : Fin d, (c i : ℂ) * (ζ ^ (i.val + 1) + ζ ^ (2 ^ k - (i.val + 1)))
        = ∑ i : Fin d, (c i : ℂ) *
            (2 * Complex.I * (Real.sin (Real.pi * ((i.val + 1 : ℕ) : ℝ) / (2 ^ k : ℕ)) : ℂ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hζ_sin (i.val + 1) (by omega)]
      _ = (2 * Complex.I) * (∑ i : Fin d, (c i : ℂ) *
            (Real.sin (Real.pi * ((i.val + 1 : ℕ) : ℝ) / (2 ^ k : ℕ)) : ℂ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := hmul
  have hdvd : minpoly ℚ ζ ∣ P := minpoly.dvd ℚ ζ haeval
  have hP_zero : P = 0 := by
    by_contra hne
    have hdeg_min : (minpoly ℚ ζ).natDegree = 2 ^ k := by
      rw [hmin]
      simp
    have hdeg_le : 2 ^ k ≤ P.natDegree := hdeg_min ▸ Polynomial.natDegree_le_of_dvd hdvd hne
    have hnat_lt : P.natDegree < 2 ^ k := by
      refine natDegree_finset_sum_lt Finset.univ _ (pow_pos (by decide) k) fun i _ ↦ ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.natDegree_X_pow_le _).trans_lt (by omega)
      · exact (Polynomial.natDegree_X_pow_le _).trans_lt (by omega)
    omega
  have hcoeff : P.coeff (j.val + 1) = 0 := by rw [hP_zero, Polynomial.coeff_zero]
  have hcalc : P.coeff (j.val + 1) =
      if j.val + 1 = d then 2 * c j else c j := by
    dsimp [P]
    rw [coeff_finset_sum]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · split_ifs <;> (try omega) <;> ring
    · intro i _ hij
      have hne1 : j.val ≠ i.val := fun h ↦ hij (Fin.ext h.symm)
      have hne2 : j.val + 1 ≠ 2 ^ k - (i.val + 1) := by
        intro h
        have : i.val + 1 ≤ d := i.isLt
        have : j.val + 1 ≤ d := j.isLt
        omega
      simp [hne1, hne2]
    · simp
  rw [hcalc] at hcoeff
  split_ifs at hcoeff <;> linarith

/-- Injectivity of `circlePathEuclideanLength (2^k)` on edge-length multiplicity vectors
`Fin (2^k / 2) → ℕ`. -/
theorem circlePathEuclideanLength_inj_two_pow (k : ℕ) :
    Function.Injective (circlePathEuclideanLength (2 ^ k)) := by
  by_cases hk : k = 0
  · subst hk
    intro t₁ t₂ _
    ext i; exact i.elim0
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  have hdiv : 2 ^ k / 2 = 2 ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    conv_lhs => rw [hk_eq, pow_succ']
    simp
  intro t₁ t₂ heq
  have hlin := sin_pi_div_two_pow_linearIndependent_rat k hk1
  let e : Fin (2 ^ k / 2) ≃ Fin (2 ^ (k - 1)) := finCongr hdiv
  let c : Fin (2 ^ (k - 1)) → ℚ := fun i ↦ (t₁ (e.symm i) : ℚ) - (t₂ (e.symm i) : ℚ)
  have hc : ∑ i : Fin (2 ^ (k - 1)), c i •
      Real.sin (Real.pi * ((i.val + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) = 0 := by
    have hdiff : circlePathEuclideanLength (2 ^ k) t₁ -
        circlePathEuclideanLength (2 ^ k) t₂ = 0 := sub_eq_zero.mpr heq
    rw [circlePathEuclideanLength_def, circlePathEuclideanLength_def] at hdiff
    have hsum : (∑ i : Fin (2 ^ k / 2), ((t₁ i : ℝ) - (t₂ i : ℝ)) *
        Real.sin (Real.pi * ((i.val + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) = 0 := by
      have h2 : 2 * (∑ i : Fin (2 ^ k / 2), ((t₁ i : ℝ) - (t₂ i : ℝ)) *
          Real.sin (Real.pi * ((i.val + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) = 0 := by
        rw [Finset.mul_sum]
        calc ∑ i : Fin (2 ^ k / 2), 2 * (((t₁ i : ℝ) - (t₂ i : ℝ)) *
              Real.sin (Real.pi * ((i.val + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)))
            = ∑ i : Fin (2 ^ k / 2),
                ((t₁ i : ℝ) * (2 * Real.sin (Real.pi * ((i.val + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)))
                  - (t₂ i : ℝ) *
                    (2 * Real.sin (Real.pi * ((i.val + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)))) := by
              refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = circlePathEuclideanLength (2 ^ k) t₁ - circlePathEuclideanLength (2 ^ k) t₂ := by
              rw [Finset.sum_sub_distrib]
              rfl
          _ = 0 := hdiff
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have heqv := Equiv.sum_comp e.symm (fun i : Fin (2 ^ k / 2) ↦
      ((t₁ i : ℝ) - (t₂ i : ℝ)) * Real.sin (Real.pi * ((i.val + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)))
    rw [← heqv] at hsum
    simpa [c, Rat.smul_def, e] using hsum
  have hc0 := Fintype.linearIndependent_iff.mp hlin c hc
  ext i
  have hi := hc0 (e i)
  have hsub : (t₁ i : ℚ) - (t₂ i : ℚ) = 0 := by simpa [c] using hi
  have heq_q : (t₁ i : ℚ) = (t₂ i : ℚ) := sub_eq_zero.mp hsub
  exact_mod_cast heq_q

/-- **McKay–Peters theorem for powers of 2**: when `n = 2^k`, OEIS A030077 and OEIS A352568
coincide (`numRealizableEuclideanPathLengths (2^k) = numRealizablePathEdgeLengths (2^k)`). -/
theorem numRealizableEuclideanPathLengths_two_pow_eq (k : ℕ) :
    numRealizableEuclideanPathLengths (2 ^ k) = numRealizablePathEdgeLengths (2 ^ k) := by
  rw [numRealizableEuclideanPathLengths_def, realizableEuclideanPathLengths_def,
    numRealizablePathEdgeLengths_def]
  exact Set.ncard_image_of_injective _ (circlePathEuclideanLength_inj_two_pow k)

end EuclideanLengthsA030077

end SimpleGraph
