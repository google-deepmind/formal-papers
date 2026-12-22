module

public import Mathlib.Dynamics.PeriodicPts.Defs

import Mathlib.Data.Set.Finite.Lattice

/-!
# Single-Map Preperiodic Loci and Commuting Iterate Invariance

This module defines the single-map preperiodic locus $\mathrm{Prep}(f)$
(`Dynamics.singlePreperiodicSet`) of a self-map $f: V \to V$ and proves its characterizations via
periodic-point tails (`Function.periodicPts`) and forward-orbit finiteness, complete invariance
$f^{-1}(\mathrm{Prep}(f)) = \mathrm{Prep}(f)$, iterate invariance $\mathrm{Prep}(f^{[a]}) =
\mathrm{Prep}(f)$ for $a \ge 1$, equality $\mathrm{Prep}(f) = \mathrm{Prep}(g)$ for finite
preperiodic loci under commuting iterates, totality on finite types, and concrete strictly
preperiodic and non-preperiodic witnesses on $\mathbb{N}$.

## Main declarations
- `Dynamics.singlePreperiodicSet`: single-map preperiodic locus $\mathrm{Prep}(f)$.
- `Dynamics.mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts`,
  `Dynamics.mem_singlePreperiodicSet_iff_finite_range`,
  `Dynamics.singlePreperiodicSet_eq_setOf_finite_range`: periodic-tail and finite-orbit
  characterizations of $\mathrm{Prep}(f)$.
- `Dynamics.mapsTo_singlePreperiodicSet`, `Dynamics.preimage_singlePreperiodicSet`,
  `Dynamics.singlePreperiodicSet_iterate`,
  `Dynamics.singlePreperiodicSet_eq_of_commute_iterate_of_finite`: forward/backward invariance,
  iterate invariance, and equality under commuting positive iterates.

## Source correspondence
- Section: `Dynamics.singlePreperiodicSet`
- Definition: `Dynamics.singlePreperiodicSet`,
  `Dynamics.singlePreperiodicSet_def`, `Dynamics.mem_singlePreperiodicSet_iff`
- Theorem:
  `Dynamics.mem_singlePreperiodicSet_iff_exists_pos_add`,
  `Dynamics.mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts`,
  `Dynamics.periodicPts_subset_singlePreperiodicSet`,
  `Dynamics.fixedPoints_subset_singlePreperiodicSet`, `Dynamics.singlePreperiodicSet_id`,
  `Dynamics.singlePreperiodicSet_const`, `Dynamics.mem_singlePreperiodicSet_iff_finite_range`,
  `Dynamics.singlePreperiodicSet_eq_setOf_finite_range`,
  `Dynamics.mem_singlePreperiodicSet_of_commute`,
  `Dynamics.mapsTo_singlePreperiodicSet_of_commute`,
  `Dynamics.image_singlePreperiodicSet_subset_of_commute`,
  `Dynamics.mapsTo_singlePreperiodicSet`, `Dynamics.mem_singlePreperiodicSet_apply_iff`,
  `Dynamics.preimage_singlePreperiodicSet`, `Dynamics.singlePreperiodicSet_iterate`,
  `Dynamics.singlePreperiodicSet_subset_of_commute_iterate_of_finite`,
  `Dynamics.singlePreperiodicSet_eq_of_commute_iterate_of_finite`,
  `Dynamics.singlePreperiodicSet_eq_univ_of_finite`,
  `Dynamics.two_mem_singlePreperiodicSet_sdiff_periodicPts_div_two`,
  `Dynamics.notMem_singlePreperiodicSet_succ`

## References

* M. V. Yashina, A. G. Tatashev, M. J. Fomina, *Discrete two-countour system with
  one-directional motion*, arXiv:2104.09464 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section PreperiodicSet

namespace Dynamics

open Function

variable {V : Type*}

/-- Let $f : V \to V$ be a self-map of a type $V$. The single-map preperiodic locus
$\mathrm{Prep}(f)$ is the set of points $x \in V$ for which there exist natural numbers $m < n$
such that $f^{[m]}(x) = f^{[n]}(x)$. -/
def singlePreperiodicSet (f : V → V) : Set V :=
  {x : V | ∃ m n : ℕ, m < n ∧ (f^[m]) x = (f^[n]) x}

/-- Definitional equality for `Dynamics.singlePreperiodicSet`. -/
lemma singlePreperiodicSet_def (f : V → V) :
    singlePreperiodicSet f = {x : V | ∃ m n : ℕ, m < n ∧ (f^[m]) x = (f^[n]) x} :=
  rfl

/-- Simp characterization of membership in `Dynamics.singlePreperiodicSet`:
$x \in \mathrm{Prep}(f)$ if and only if $f^{[m]}(x) = f^{[n]}(x)$ for some $m < n$ in
$\mathbb{N}$. -/
@[simp, grind =] lemma mem_singlePreperiodicSet_iff (f : V → V) (x : V) :
    x ∈ singlePreperiodicSet f ↔ ∃ m n : ℕ, m < n ∧ (f^[m]) x = (f^[n]) x :=
  Iff.rfl

/-- A point $x \in V$ belongs to `Dynamics.singlePreperiodicSet` for $f$ if and only if there exist
$m, n \in \mathbb{N}$ with $0 < n$ and $f^{[n + m]}(x) = f^{[m]}(x)$. -/
lemma mem_singlePreperiodicSet_iff_exists_pos_add (f : V → V) (x : V) :
    x ∈ singlePreperiodicSet f ↔ ∃ m n : ℕ, 0 < n ∧ (f^[n + m]) x = (f^[m]) x := by
  rw [mem_singlePreperiodicSet_iff]
  constructor
  · rintro ⟨m, n, hmn, heq⟩
    refine ⟨m, n - m, by omega, ?_⟩
    have hadd : n - m + m = n := Nat.sub_add_cancel hmn.le
    rw [hadd, heq]
  · rintro ⟨m, n, hn, heq⟩
    exact ⟨m, n + m, by omega, heq.symm⟩

/-- A point $x \in V$ belongs to `Dynamics.singlePreperiodicSet` for $f$ if and only if some
forward iterate $f^{[m]}(x)$ ($m \in \mathbb{N}$) belongs to `Function.periodicPts` for $f$. -/
theorem mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts (f : V → V) (x : V) :
    x ∈ singlePreperiodicSet f ↔ ∃ m : ℕ, (f^[m]) x ∈ Function.periodicPts f := by
  rw [mem_singlePreperiodicSet_iff_exists_pos_add]
  simp only [mem_periodicPts, IsPeriodicPt, IsFixedPt, ← iterate_add_apply]

/-- Every periodic point of $f : V \to V$ belongs to `Dynamics.singlePreperiodicSet` of $f$. -/
theorem periodicPts_subset_singlePreperiodicSet (f : V → V) :
    Function.periodicPts f ⊆ singlePreperiodicSet f :=
  fun x hx ↦ (mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts f x).mpr ⟨0, hx⟩

/-- Every fixed point of $f : V \to V$ belongs to `Dynamics.singlePreperiodicSet` of $f$. -/
theorem fixedPoints_subset_singlePreperiodicSet (f : V → V) :
    Function.fixedPoints f ⊆ singlePreperiodicSet f :=
  fun _ hx ↦ ⟨0, 1, Nat.zero_lt_one, hx.symm⟩

/-- The preperiodic locus of the identity map on $V$ is `Set.univ`. -/
theorem singlePreperiodicSet_id : singlePreperiodicSet (id : V → V) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ ⟨0, 1, Nat.zero_lt_one, rfl⟩

/-- The preperiodic locus of any constant self-map $x \mapsto c$ on $V$ is `Set.univ`. -/
theorem singlePreperiodicSet_const (c : V) :
    singlePreperiodicSet (fun _ ↦ c) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ ⟨1, 2, by omega, rfl⟩

/-- A point $x \in V$ belongs to `Dynamics.singlePreperiodicSet` for $f$ if and only if its forward
orbit $\{f^{[k]}(x) \mid k \in \mathbb{N}\}$ is finite. -/
theorem mem_singlePreperiodicSet_iff_finite_range (f : V → V) (x : V) :
    x ∈ singlePreperiodicSet f ↔ (Set.range (fun k : ℕ ↦ (f^[k]) x)).Finite := by
  classical
  constructor
  · intro hx
    rcases (mem_singlePreperiodicSet_iff_exists_pos_add f x).mp hx with ⟨m, n, hn, hper⟩
    have hex : ∀ k : ℕ, ∃ r < n + m, (f^[k]) x = (f^[r]) x := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        by_cases hlt : k < n + m
        · exact ⟨k, hlt, rfl⟩
        · push Not at hlt
          have hk_eq : k = (k - (n + m)) + (n + m) := (Nat.sub_add_cancel hlt).symm
          have hkm_eq : (k - (n + m)) + m = k - n := by omega
          have hstep : (f^[k]) x = (f^[k - n]) x := by
            calc (f^[k]) x = (f^[(k - (n + m)) + (n + m)]) x := by rw [← hk_eq]
              _ = (f^[k - (n + m)]) ((f^[n + m]) x) := Function.iterate_add_apply f _ _ x
              _ = (f^[k - (n + m)]) ((f^[m]) x) := by rw [hper]
              _ = (f^[(k - (n + m)) + m]) x := (Function.iterate_add_apply f _ _ x).symm
              _ = (f^[k - n]) x := by rw [hkm_eq]
          rcases ih (k - n) (by omega) with ⟨r, hr, hreq⟩
          exact ⟨r, hr, hstep.trans hreq⟩
    refine (((Finset.range (n + m)).finite_toSet).image (fun r ↦ (f^[r]) x)).subset ?_
    rintro _ ⟨k, rfl⟩
    rcases hex k with ⟨r, hr, hreq⟩
    exact ⟨r, Finset.mem_coe.mpr (Finset.mem_range.mpr hr), hreq.symm⟩
  · intro hfin
    rw [mem_singlePreperiodicSet_iff]
    by_contra hnot
    have hinj : Function.Injective (fun k : Fin (hfin.toFinset.card + 1) ↦ (f^[k]) x) := by
      intro k₁ k₂ heq
      dsimp only at heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hnot ⟨k₁, k₂, hlt, heq⟩
      · exact hnot ⟨k₂, k₁, hgt, heq.symm⟩
    let emb : Fin (hfin.toFinset.card + 1) ↪ V := ⟨fun k ↦ (f^[k]) x, hinj⟩
    have hsub : Finset.univ.map emb ⊆ hfin.toFinset := by
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨k, _, rfl⟩
      exact hfin.mem_toFinset.mpr ⟨k, rfl⟩
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard
    omega

/-- The preperiodic locus `Dynamics.singlePreperiodicSet` for $f$ equals the set of points whose
forward orbit under $f$ is finite. -/
theorem singlePreperiodicSet_eq_setOf_finite_range (f : V → V) :
    singlePreperiodicSet f = {x : V | (Set.range (fun k : ℕ ↦ (f^[k]) x)).Finite} := by
  ext x
  exact mem_singlePreperiodicSet_iff_finite_range f x

/-- If $g : V \to V$ commutes with $f : V \to V$ and $x \in \mathrm{Prep}(f)$, then
$g(x) \in \mathrm{Prep}(f)$. -/
lemma mem_singlePreperiodicSet_of_commute {f g : V → V} (hcomm : Function.Commute g f) {x : V}
    (hx : x ∈ singlePreperiodicSet f) : g x ∈ singlePreperiodicSet f := by
  rcases hx with ⟨m, n, hmn, hx⟩
  refine ⟨m, n, hmn, ?_⟩
  rw [← (hcomm.iterate_right m) x, hx, (hcomm.iterate_right n) x]

/-- Any map $g : V \to V$ commuting with $f : V \to V$ maps `Dynamics.singlePreperiodicSet` of $f$
into itself. -/
lemma mapsTo_singlePreperiodicSet_of_commute {f g : V → V} (hcomm : Function.Commute g f) :
    Set.MapsTo g (singlePreperiodicSet f) (singlePreperiodicSet f) :=
  fun _ hx ↦ mem_singlePreperiodicSet_of_commute hcomm hx

/-- Any map $g : V \to V$ commuting with $f : V \to V$ satisfies
$g(\mathrm{Prep}(f)) \subseteq \mathrm{Prep}(f)$. -/
lemma image_singlePreperiodicSet_subset_of_commute {f g : V → V} (hcomm : Function.Commute g f) :
    g '' singlePreperiodicSet f ⊆ singlePreperiodicSet f :=
  (mapsTo_singlePreperiodicSet_of_commute hcomm).image_subset

/-- For any self-map $f : V \to V$, `Dynamics.singlePreperiodicSet` of $f$ is forward-invariant
under $f$. -/
theorem mapsTo_singlePreperiodicSet (f : V → V) :
    Set.MapsTo f (singlePreperiodicSet f) (singlePreperiodicSet f) :=
  mapsTo_singlePreperiodicSet_of_commute (Function.Commute.refl f)

/-- For any self-map $f : V \to V$ and $x \in V$, $f(x) \in \mathrm{Prep}(f)$ if and only if
$x \in \mathrm{Prep}(f)$. -/
theorem mem_singlePreperiodicSet_apply_iff {f : V → V} {x : V} :
    f x ∈ singlePreperiodicSet f ↔ x ∈ singlePreperiodicSet f := by
  refine ⟨?_, fun hx ↦ mapsTo_singlePreperiodicSet f hx⟩
  rintro ⟨m, n, hmn, heq⟩
  refine ⟨m + 1, n + 1, Nat.add_lt_add_right hmn 1, ?_⟩
  simpa only [Function.iterate_succ_apply] using heq

/-- Complete preimage invariance of `Dynamics.singlePreperiodicSet`:
$f^{-1}(\mathrm{Prep}(f)) = \mathrm{Prep}(f)$. -/
theorem preimage_singlePreperiodicSet (f : V → V) :
    f ⁻¹' singlePreperiodicSet f = singlePreperiodicSet f :=
  Set.ext fun _ ↦ mem_singlePreperiodicSet_apply_iff

/-- For every integer $a \ge 1$, the preperiodic locus of the iterate $f^{[a]}$ coincides with the
preperiodic locus of $f$: $\mathrm{Prep}(f^{[a]}) = \mathrm{Prep}(f)$. -/
theorem singlePreperiodicSet_iterate (f : V → V) {a : ℕ} (ha : 1 ≤ a) :
    singlePreperiodicSet (f^[a]) = singlePreperiodicSet f := by
  ext x
  constructor
  · rintro ⟨m, n, hmn, hx⟩
    have hlt : a * m < a * n := Nat.mul_lt_mul_of_pos_left hmn (by omega)
    refine ⟨a * m, a * n, hlt, ?_⟩
    rw [Function.iterate_mul, Function.iterate_mul, hx]
  · intro hx
    rw [mem_singlePreperiodicSet_iff_finite_range] at hx ⊢
    refine hx.subset ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨a * k, ?_⟩
    dsimp only
    rw [Function.iterate_mul]

/-- If $\mathrm{Prep}(f)$ is finite and $f^{[a]}$ commutes with $g^{[b]}$ for $a, b \ge 1$, then
$\mathrm{Prep}(f) \subseteq \mathrm{Prep}(g)$. -/
theorem singlePreperiodicSet_subset_of_commute_iterate_of_finite {f g : V → V}
    (hfin : (singlePreperiodicSet f).Finite) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcomm : Function.Commute (f^[a]) (g^[b])) :
    singlePreperiodicSet f ⊆ singlePreperiodicSet g := by
  intro x hx
  rw [← singlePreperiodicSet_iterate g hb, mem_singlePreperiodicSet_iff_finite_range]
  refine hfin.subset ?_
  rintro _ ⟨k, rfl⟩
  rw [← singlePreperiodicSet_iterate f ha] at hx ⊢
  exact mem_singlePreperiodicSet_of_commute (hcomm.symm.iterate_left k) hx

/-- If both $\mathrm{Prep}(f)$ and $\mathrm{Prep}(g)$ are finite and $f^{[a]}$ commutes with
$g^{[b]}$ for $a, b \ge 1$, then $\mathrm{Prep}(f) = \mathrm{Prep}(g)$. -/
theorem singlePreperiodicSet_eq_of_commute_iterate_of_finite {f g : V → V}
    (hfin_f : (singlePreperiodicSet f).Finite) (hfin_g : (singlePreperiodicSet g).Finite)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcomm : Function.Commute (f^[a]) (g^[b])) :
    singlePreperiodicSet f = singlePreperiodicSet g :=
  Set.Subset.antisymm
    (singlePreperiodicSet_subset_of_commute_iterate_of_finite hfin_f ha hb hcomm)
    (singlePreperiodicSet_subset_of_commute_iterate_of_finite hfin_g hb ha hcomm.symm)

end Dynamics

end PreperiodicSet

section FinitePreperiodicSet

namespace Dynamics

variable {V : Type*} [Finite V]

/-- On a finite type $V$, every point is preperiodic under any self-map $f : V \to V$. -/
theorem singlePreperiodicSet_eq_univ_of_finite (f : V → V) :
    singlePreperiodicSet f = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    (mem_singlePreperiodicSet_iff_finite_range f x).mpr (Set.toFinite _)

end Dynamics

end FinitePreperiodicSet

section PreperiodicSetExamples

namespace Dynamics

/-- Under the halving map $n \mapsto \lfloor n / 2 \rfloor$ on $\mathbb{N}$, the point $2$ is
strictly preperiodic: $2 \in \mathrm{Prep}(n \mapsto \lfloor n / 2 \rfloor) \setminus
\mathrm{Per}(n \mapsto \lfloor n / 2 \rfloor)$. -/
theorem two_mem_singlePreperiodicSet_sdiff_periodicPts_div_two :
    (2 : ℕ) ∈ singlePreperiodicSet (fun n : ℕ ↦ n / 2) \
      Function.periodicPts (fun n : ℕ ↦ n / 2) := by
  refine ⟨⟨2, 3, by omega, rfl⟩, ?_⟩
  rintro ⟨k, hk, hper⟩
  have hle : ∀ m : ℕ, ((fun n : ℕ ↦ n / 2)^[m + 1]) 2 ≤ 1 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Function.iterate_succ_apply' (fun n : ℕ ↦ n / 2) (m + 1) 2]
      omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h1 := hle m
  have h2 : ((fun n : ℕ ↦ n / 2)^[m + 1]) 2 = 2 := hper
  omega

/-- Under the successor shift $m \mapsto m + 1$ on $\mathbb{N}$, no point $n \in \mathbb{N}$
belongs to `Dynamics.singlePreperiodicSet`. -/
theorem notMem_singlePreperiodicSet_succ (n : ℕ) :
    n ∉ singlePreperiodicSet (fun m : ℕ ↦ m + 1) := by
  rintro ⟨m, k, hmk, heq⟩
  have hiter : ∀ j : ℕ, ((fun x : ℕ ↦ x + 1)^[j]) n = n + j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      omega
  rw [hiter m, hiter k] at heq
  omega

end Dynamics

end PreperiodicSetExamples
