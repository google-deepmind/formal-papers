module

public import PaperLib.Dynamics.SymbolicDynamics.UniqueErgodicity

/-!
# Toeplitz Points, Toeplitz Subshifts, and the Gottschalk–Hedlund Isochronous Criterion

This module develops the theory of bi-infinite Toeplitz points and Toeplitz subshifts over an
arbitrary alphabet `α`, including common-period existence on finite coordinate sets, uniform
recurrence and minimality of Toeplitz subshifts, the Gottschalk–Hedlund isochronous
characterization of Toeplitz orbit closures, and nontrivial separation witnesses over `Bool`.

## Main declarations

* `SymbolicDynamics.FullShift.IsToeplitzPoint`, `isToeplitzPoint_def`, `isToeplitzPoint_iff`,
  `IsToeplitzPoint.shift`, `isToeplitzPoint_shift_iff`, `isToeplitzPoint_const`,
  `IsToeplitzPoint.comp`, `IsToeplitzPoint.exists_common_period`,
  `IsToeplitzPoint.isUniformlyRecurrentBiInfinite`: bi-infinite Toeplitz sequences, shift
  invariance, finite common periods, and uniform recurrence.
* `SymbolicDynamics.FullShift.Subshift.IsToeplitz`, `Subshift.isToeplitz_def`,
  `Subshift.isToeplitz_iff`, `Subshift.isToeplitz_iff_exists_eq_hull`,
  `Subshift.IsToeplitz.nonempty`, `IsToeplitzPoint.isToeplitz_hull`,
  `isMinimalSubset_hull_of_isUniformlyRecurrentBiInfinite`,
  `Subshift.IsToeplitz.isMinimalSubset_restrictShift`: Toeplitz subshifts and topological
  minimality over discrete alphabets.
* `SymbolicDynamics.FullShift.isToeplitz_hull_of_forall_exists_arithProg`,
  `SymbolicDynamics.FullShift.forall_exists_arithProg_of_isToeplitz_hull`,
  `SymbolicDynamics.FullShift.isToeplitz_hull_iff_forall_exists_arithProg`: Gottschalk–Hedlund
  isochronous characterization of when `Subshift.hull {x}` is a Toeplitz subshift.
* `SymbolicDynamics.FullShift.isToeplitzPoint_altBool`,
  `SymbolicDynamics.FullShift.isToeplitz_hull_altBool`,
  `SymbolicDynamics.FullShift.isToeplitz_hull_const_false`,
  `SymbolicDynamics.FullShift.not_isToeplitzPoint_indicatorZero`,
  `SymbolicDynamics.FullShift.not_isToeplitz_hull_indicatorZero`: nontrivial positive and negative
  separation witnesses over `Bool`.
-/

@[expose] public section

open Set

namespace SymbolicDynamics.FullShift

/-! ### 1. Toeplitz Points -/

section ToeplitzPoints

variable {α : Type*}

/-- A bi-infinite sequence `x : ℤ → α` is a **Toeplitz point** if every coordinate `i : ℤ`
belongs to a bi-infinite monochromatic arithmetic progression `i + m * n` (`m : ℤ`) of positive
period `n : ℕ`. -/
def IsToeplitzPoint (x : ℤ → α) : Prop :=
  ∀ i : ℤ, ∃ n : ℕ, 0 < n ∧ ∀ m : ℤ, x (i + m * (n : ℤ)) = x i

/-- Definitional expansion of `IsToeplitzPoint`. -/
theorem isToeplitzPoint_def (x : ℤ → α) :
    IsToeplitzPoint x =
      ∀ i : ℤ, ∃ n : ℕ, 0 < n ∧ ∀ m : ℤ, x (i + m * (n : ℤ)) = x i := rfl

/-- Characterization of `IsToeplitzPoint x` by coordinatewise periodic progressions. -/
@[simp, grind =]
theorem isToeplitzPoint_iff {x : ℤ → α} :
    IsToeplitzPoint x ↔
      ∀ i : ℤ, ∃ n : ℕ, 0 < n ∧ ∀ m : ℤ, x (i + m * (n : ℤ)) = x i := Iff.rfl

/-- Every shift translate of a Toeplitz point is again a Toeplitz point. -/
theorem IsToeplitzPoint.shift {x : ℤ → α} (hx : IsToeplitzPoint x) (s : ℤ) :
    IsToeplitzPoint (shift s x) := fun i ↦ by
  obtain ⟨n, hn, hper⟩ := hx (s + i)
  refine ⟨n, hn, fun m ↦ ?_⟩
  rw [shift_apply, shift_apply, ← add_assoc]
  exact hper m

/-- Being a Toeplitz point is invariant under arbitrary shifts `shift s`. -/
theorem isToeplitzPoint_shift_iff {x : ℤ → α} (s : ℤ) :
    IsToeplitzPoint (shift s x) ↔ IsToeplitzPoint x :=
  ⟨fun h ↦ by
    have h' := h.shift (-s)
    rwa [← shift_add, add_neg_cancel, shift_zero] at h',
   fun h ↦ h.shift s⟩

/-- Every constant bi-infinite sequence is a Toeplitz point. -/
theorem isToeplitzPoint_const (a : α) : IsToeplitzPoint (fun _ : ℤ ↦ a) :=
  fun _ ↦ ⟨1, Nat.one_pos, fun _ ↦ rfl⟩

/-- Post-composition of a Toeplitz point with any map `f : α → β` is again a Toeplitz point. -/
theorem IsToeplitzPoint.comp {β : Type*} {x : ℤ → α} (hx : IsToeplitzPoint x) (f : α → β) :
    IsToeplitzPoint (f ∘ x) := fun i ↦ by
  obtain ⟨n, hn, hper⟩ := hx i
  exact ⟨n, hn, fun m ↦ congrArg f (hper m)⟩

/-- On any finite set of indices `S : Finset ℤ`, a Toeplitz point admits a single positive common
period `N` valid simultaneously at every `i ∈ S`. -/
theorem IsToeplitzPoint.exists_common_period {x : ℤ → α} (hx : IsToeplitzPoint x)
    (S : Finset ℤ) :
    ∃ N : ℕ, 0 < N ∧ ∀ i ∈ S, ∀ m : ℤ, x (i + m * (N : ℤ)) = x i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, Nat.one_pos, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert a s _ ih =>
    obtain ⟨n₁, hn₁, h₁⟩ := hx a
    obtain ⟨n₂, hn₂, h₂⟩ := ih
    refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, fun i hi m ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · rw [Nat.cast_mul, mul_comm (n₁ : ℤ) (n₂ : ℤ), ← mul_assoc]
      exact h₁ (m * (n₂ : ℤ))
    · rw [Nat.cast_mul, ← mul_assoc]
      exact h₂ i his (m * (n₁ : ℤ))

/-- Every Toeplitz point `x : ℤ → α` is uniformly recurrent as a bi-infinite word. -/
theorem IsToeplitzPoint.isUniformlyRecurrentBiInfinite {x : ℤ → α} (hx : IsToeplitzPoint x) :
    InfiniteWord.IsUniformlyRecurrentBiInfinite x := by
  rw [InfiniteWord.isUniformlyRecurrentBiInfinite_iff]
  intro u hu
  obtain ⟨i₀, hi₀⟩ := InfiniteWord.mem_biLanguage_iff.mp hu
  obtain ⟨N, hN, hper⟩ := hx.exists_common_period (Finset.Ico i₀ (i₀ + (u.length : ℤ)))
  have hN_pos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
  refine ⟨u.length + N, fun j ↦ ?_⟩
  let q : ℤ := (i₀ - j) / (N : ℤ)
  let r : ℤ := (i₀ - j) % (N : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg (i₀ - j) hN_pos.ne'
  have hr_lt : r < (N : ℤ) := Int.emod_lt_of_pos (i₀ - j) hN_pos
  have hdiv : (N : ℤ) * q + r = i₀ - j := Int.mul_ediv_add_emod (i₀ - j) (N : ℤ)
  have hpos : i₀ + (-q) * (N : ℤ) = j + r := by linarith
  refine ⟨i₀ + (-q) * (N : ℤ), by omega, by push_cast; omega, ?_⟩
  rw [← hi₀]
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
  simp only [InfiniteWord.length_biSlice] at hk
  have hmem : i₀ + (k : ℤ) ∈ Finset.Ico i₀ (i₀ + (u.length : ℤ)) :=
    Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  rw [show i₀ + (-q) * (N : ℤ) + (k : ℤ) = (i₀ + (k : ℤ)) + (-q) * (N : ℤ) by ring]
  exact hper (i₀ + (k : ℤ)) hmem (-q)

end ToeplitzPoints

/-! ### 2. Toeplitz Subshifts and Minimality -/

section ToeplitzSubshifts

variable {α : Type*} [TopologicalSpace α]

/-- A two-sided subshift `X : Subshift α ℤ` is a **Toeplitz subshift** if it is generated as the
closed shift hull of a Toeplitz point `x ∈ X`. -/
def Subshift.IsToeplitz (X : Subshift α ℤ) : Prop :=
  ∃ x ∈ X, IsToeplitzPoint x ∧ X = Subshift.hull {x}

/-- Definitional expansion of `Subshift.IsToeplitz`. -/
theorem Subshift.isToeplitz_def (X : Subshift α ℤ) :
    X.IsToeplitz = ∃ x ∈ X, IsToeplitzPoint x ∧ X = Subshift.hull {x} := rfl

/-- Characterization of `Subshift.IsToeplitz`. -/
@[simp, grind =]
theorem Subshift.isToeplitz_iff {X : Subshift α ℤ} :
    X.IsToeplitz ↔ ∃ x ∈ X, IsToeplitzPoint x ∧ X = Subshift.hull {x} := Iff.rfl

/-- A two-sided subshift `X` is Toeplitz if and only if `X = Subshift.hull {x}` for some
Toeplitz point `x : ℤ → α`. -/
theorem Subshift.isToeplitz_iff_exists_eq_hull {X : Subshift α ℤ} :
    X.IsToeplitz ↔ ∃ x : ℤ → α, IsToeplitzPoint x ∧ X = Subshift.hull {x} :=
  ⟨fun ⟨x, _, hx, hX⟩ ↦ ⟨x, hx, hX⟩,
   fun ⟨x, hx, hX⟩ ↦ ⟨x, hX ▸ Subshift.subset_hull ({x} : Set (ℤ → α)) rfl, hx, hX⟩⟩

/-- Every Toeplitz subshift is nonempty. -/
theorem Subshift.IsToeplitz.nonempty {X : Subshift α ℤ} (hX : X.IsToeplitz) :
    (X : Set (ℤ → α)).Nonempty :=
  let ⟨x, hx, _, _⟩ := hX; ⟨x, hx⟩

/-- The closed shift hull of any Toeplitz point is a Toeplitz subshift. -/
theorem IsToeplitzPoint.isToeplitz_hull {x : ℤ → α} (hx : IsToeplitzPoint x) :
    (Subshift.hull ({x} : Set (ℤ → α))).IsToeplitz :=
  ⟨x, Subshift.subset_hull ({x} : Set (ℤ → α)) rfl, hx, rfl⟩

/-- Over any discrete alphabet `α`, the closed shift hull of a uniformly recurrent bi-infinite
word `w : ℤ → α` is minimal under the unit shift `restrictShift 1`. -/
theorem isMinimalSubset_hull_of_isUniformlyRecurrentBiInfinite [DiscreteTopology α] {w : ℤ → α}
    (hw : InfiniteWord.IsUniformlyRecurrentBiInfinite w) :
    Dynamics.IsMinimalSubset ((Subshift.hull ({w} : Set (ℤ → α))).restrictShift (1 : ℤ))
      Set.univ := by
  let X := Subshift.hull ({w} : Set (ℤ → α))
  rw [Dynamics.isMinimalSubset_univ_iff (X.continuous_restrictShift 1)]
  refine ⟨⟨⟨w, Subshift.subset_hull _ rfl⟩⟩, fun y ↦ ?_⟩
  rw [dense_iff_inter_open]
  intro V hVo ⟨z, hzV⟩
  obtain ⟨W, hWo, hWV⟩ := isOpen_induced_iff.mp hVo
  have hzW : z.val ∈ W := by rwa [← hWV] at hzV
  obtain ⟨U, u, hu, hpi⟩ := isOpen_pi_iff.mp hWo z.val hzW
  have hcyl : cylinder U z.val ⊆ W := fun p hp ↦
    hpi fun i hi ↦ (hp i (Finset.mem_coe.mp hi)).symm ▸ (hu i (Finset.mem_coe.mp hi)).2
  by_cases hUne : U.Nonempty
  · let a : ℤ := U.min' hUne
    let b : ℤ := U.max' hUne
    let L : ℕ := (b - a + 1).toNat
    have hab : a ≤ b := Finset.min'_le U b (Finset.max'_mem U hUne)
    let v : List α := InfiniteWord.biSlice z.val a L
    have hv_len : v.length = L := InfiniteWord.length_biSlice z.val a L
    have hv_lang : v ∈ InfiniteWord.biLanguage w := by
      rw [InfiniteWord.mem_biLanguage_iff, hv_len]
      exact (mem_hull_singleton_iff w z.val).mp z.property a L
    obtain ⟨R, hR⟩ := InfiniteWord.isUniformlyRecurrentBiInfinite_iff.mp hw v hv_lang
    obtain ⟨j, hj⟩ := (mem_hull_singleton_iff w y.val).mp y.property a R
    obtain ⟨i, hji, hiR, hislice⟩ := hR j
    rw [hv_len] at hiR hislice
    let n : ℕ := (i - j).toNat
    have hjn : j + (n : ℤ) = i := by omega
    refine ⟨(X.restrictShift (1 : ℤ))^[n] y, ?_, ⟨n, rfl⟩⟩
    rw [← hWV]
    refine hcyl fun t ht ↦ ?_
    have hat : a ≤ t := Finset.min'_le U t ht
    have htb : t ≤ b := Finset.le_max' U t ht
    let k : ℕ := (t - a).toNat
    have hak : a + (k : ℤ) = t := by omega
    have hkL : k < L := by omega
    have hnkR : n + k < R := by omega
    have hget_z : (InfiniteWord.biSlice w i L)[k]? = (InfiniteWord.biSlice z.val a L)[k]? :=
      congrArg (·[k]?) hislice
    have hwy : w (j + ((n + k : ℕ) : ℤ)) = y.val (a + ((n + k : ℕ) : ℤ)) := by
      have h1 : n + k < (InfiniteWord.biSlice w j R).length := by
        rw [InfiniteWord.length_biSlice]; exact hnkR
      have h2 : n + k < (InfiniteWord.biSlice y.val a R).length := by
        rw [InfiniteWord.length_biSlice]; exact hnkR
      have h' := congrArg (·[n + k]?) hj
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
        InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice] at h'
      exact Option.some.inj h'
    have hwz : w (i + (k : ℤ)) = z.val (a + (k : ℤ)) := by
      have h1 : k < (InfiniteWord.biSlice w i L).length := by
        rw [InfiniteWord.length_biSlice]; exact hkL
      have h2 : k < (InfiniteWord.biSlice z.val a L).length := by
        rw [InfiniteWord.length_biSlice]; exact hkL
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
        InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice] at hget_z
      exact Option.some.inj hget_z
    change (((X.restrictShift (1 : ℤ))^[n] y : X) : ℤ → α) t = z.val t
    rw [Subshift.coe_restrictShift_iterate, shift_apply]
    have ht1 : (n : ℤ) + t = a + ((n + k : ℕ) : ℤ) := by push_cast; omega
    have ht2 : j + ((n + k : ℕ) : ℤ) = i + (k : ℤ) := by push_cast; omega
    rw [ht1, ← hwy, ht2, hwz, hak]
  · rw [Finset.not_nonempty_iff_eq_empty] at hUne
    subst hUne
    refine ⟨(X.restrictShift (1 : ℤ))^[0] y, ?_, ⟨0, rfl⟩⟩
    rw [← hWV]
    exact hcyl fun _ h ↦ (Finset.notMem_empty _ h).elim

/-- Every Toeplitz subshift over a discrete alphabet is minimal under the unit shift
`restrictShift 1`. -/
theorem Subshift.IsToeplitz.isMinimalSubset_restrictShift [DiscreteTopology α] {X : Subshift α ℤ}
    (hX : X.IsToeplitz) :
    Dynamics.IsMinimalSubset (X.restrictShift (1 : ℤ)) Set.univ := by
  obtain ⟨x, _, hx, rfl⟩ := hX
  exact isMinimalSubset_hull_of_isUniformlyRecurrentBiInfinite hx.isUniformlyRecurrentBiInfinite

end ToeplitzSubshifts

/-! ### 3. Gottschalk–Hedlund Isochronous Criterion -/

section GottschalkHedlund

variable {α : Type*}

private def IsoInv (x : ℤ → α) (r : ℕ) (p : ℤ × ℕ × ℕ) : Prop :=
  0 < p.2.1 ∧ r + 1 ≤ p.2.2 ∧
    (∀ ℓ : ℤ, |ℓ| ≤ (p.2.2 : ℤ) → ∀ m : ℤ,
      shift p.1 x (ℓ + m * (p.2.1 : ℤ)) = shift p.1 x ℓ) ∧
    (∃ t : ℤ, ∀ u : ℤ, |u| ≤ ((r + 1 : ℕ) : ℤ) →
      |u + t| ≤ (p.2.2 : ℤ) ∧ shift p.1 x (u + t) = x u)

private lemma isoStep_base {x : ℤ → α}
    (hx : ∀ (i : ℤ) (k : ℕ), 0 < k → ∃ (j : ℤ) (n : ℕ), 0 < n ∧
      ∀ ℓ : ℤ, |ℓ| ≤ (k : ℤ) → ∀ m : ℤ, x (j + ℓ + m * (n : ℤ)) = x (i + ℓ)) :
    ∃ p : ℤ × ℕ × ℕ, IsoInv x 0 p := by
  obtain ⟨j, n, hn, hj⟩ := hx 0 1 Nat.one_pos
  refine ⟨(j, n, 1), hn, le_rfl, fun ℓ hℓ m ↦ ?_, ⟨0, fun u hu ↦ ?_⟩⟩
  · have hℓ' : |ℓ| ≤ ((1 : ℕ) : ℤ) := by simpa using hℓ
    have h1 := hj ℓ hℓ' m
    have h0 := hj ℓ hℓ' 0
    simp only [shift_apply, ← add_assoc, zero_mul, add_zero] at h1 h0 ⊢
    exact h1.trans h0.symm
  · have hu' : |u| ≤ ((1 : ℕ) : ℤ) := by simpa using hu
    refine ⟨by simpa using hu', ?_⟩
    have h0 := hj u hu' 0
    simpa only [shift_apply, zero_mul, add_zero, zero_add] using h0

private lemma isoStep_succ {x : ℤ → α}
    (hx : ∀ (i : ℤ) (k : ℕ), 0 < k → ∃ (j : ℤ) (n : ℕ), 0 < n ∧
      ∀ ℓ : ℤ, |ℓ| ≤ (k : ℤ) → ∀ m : ℤ, x (j + ℓ + m * (n : ℤ)) = x (i + ℓ))
    {r : ℕ} {p : ℤ × ℕ × ℕ} (hp : IsoInv x r p) :
    ∃ p' : ℤ × ℕ × ℕ, IsoInv x (r + 1) p' ∧
      p.2.1 ∣ p'.2.1 ∧ p.2.2 ≤ p'.2.2 ∧ (p.2.1 : ℤ) ∣ (p'.1 - p.1) := by
  rcases p with ⟨s, N, R⟩
  obtain ⟨hN, hR, _, _⟩ := hp
  dsimp only at hN hR
  let R' : ℕ := R + N + 1
  let K : ℕ := R' + N
  obtain ⟨j, n, hn, hj⟩ := hx 0 K (by omega)
  have hN_pos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
  let q : ℤ := (j - s) / (N : ℤ)
  let rem : ℤ := (j - s) % (N : ℤ)
  have hrem_nonneg : 0 ≤ rem := Int.emod_nonneg (j - s) hN_pos.ne'
  have hrem_lt : rem < (N : ℤ) := Int.emod_lt_of_pos (j - s) hN_pos
  have hdiv : (N : ℤ) * q + rem = j - s := Int.mul_ediv_add_emod (j - s) (N : ℤ)
  let s' : ℤ := s + q * (N : ℤ)
  have hs'_rem : s' + rem = j := by
    change s + q * (N : ℤ) + rem = j
    linarith
  refine ⟨(s', N * n, R'), ⟨Nat.mul_pos hN hn, by dsimp only [R']; omega, fun ℓ hℓ m ↦ ?_,
    ⟨rem, fun u hu ↦ ?_⟩⟩, dvd_mul_right N n, by dsimp only [R']; omega,
    ⟨q, by change s + q * (N : ℤ) - s = (N : ℤ) * q; ring⟩⟩
  · have hbound : |ℓ - rem| ≤ (K : ℤ) := by
      have h1 : |ℓ - rem| ≤ |ℓ| + |rem| := abs_sub ℓ rem
      have h2 : |rem| = rem := abs_of_nonneg hrem_nonneg
      have hK : (K : ℤ) = (R' : ℤ) + (N : ℤ) := by push_cast [K]; rfl
      linarith
    have hm := hj (ℓ - rem) hbound (m * (N : ℤ))
    have h0 := hj (ℓ - rem) hbound 0
    have heq1 : s' + (ℓ + m * ((N * n : ℕ) : ℤ)) = j + (ℓ - rem) + m * (N : ℤ) * (n : ℤ) := by
      push_cast; linarith
    have heq0 : s' + ℓ = j + (ℓ - rem) + 0 * (n : ℤ) := by linarith
    rw [shift_apply, shift_apply, heq1, heq0]
    exact hm.trans h0.symm
  · have hrem_abs : |rem| = rem := abs_of_nonneg hrem_nonneg
    have hR' : (R' : ℤ) = (R : ℤ) + (N : ℤ) + 1 := by push_cast [R']; rfl
    have hu_R' : |u + rem| ≤ (R' : ℤ) := by
      have h1 : |u + rem| ≤ |u| + |rem| := abs_add_le u rem
      have hR_le : ((r + 1 : ℕ) : ℤ) ≤ (R : ℤ) := Nat.cast_le.mpr hR
      push_cast at hu hR_le
      linarith
    refine ⟨hu_R', ?_⟩
    have huK : |u| ≤ (K : ℤ) := by
      have hK : (K : ℤ) = (R : ℤ) + (N : ℤ) + 1 + (N : ℤ) := by push_cast [K, R']; ring
      have hR_le : ((r + 1 : ℕ) : ℤ) ≤ (R : ℤ) := Nat.cast_le.mpr hR
      push_cast at hu hR_le
      linarith
    have h0 := hj u huK 0
    have heq : s' + (u + rem) = j + u + 0 * (n : ℤ) := by linarith
    rw [shift_apply, heq]
    simpa only [zero_add] using h0

private noncomputable def isoSeq {x : ℤ → α}
    (hx : ∀ (i : ℤ) (k : ℕ), 0 < k → ∃ (j : ℤ) (n : ℕ), 0 < n ∧
      ∀ ℓ : ℤ, |ℓ| ≤ (k : ℤ) → ∀ m : ℤ, x (j + ℓ + m * (n : ℤ)) = x (i + ℓ)) :
    (r : ℕ) → { p : ℤ × ℕ × ℕ // IsoInv x r p }
  | 0 => ⟨(isoStep_base hx).choose, (isoStep_base hx).choose_spec⟩
  | r + 1 =>
    let prev := isoSeq hx r
    ⟨(isoStep_succ hx prev.property).choose, (isoStep_succ hx prev.property).choose_spec.1⟩

private lemma isoSeq_step {x : ℤ → α}
    (hx : ∀ (i : ℤ) (k : ℕ), 0 < k → ∃ (j : ℤ) (n : ℕ), 0 < n ∧
      ∀ ℓ : ℤ, |ℓ| ≤ (k : ℤ) → ∀ m : ℤ, x (j + ℓ + m * (n : ℤ)) = x (i + ℓ)) (r : ℕ) :
    (isoSeq hx r).val.2.1 ∣ (isoSeq hx (r + 1)).val.2.1 ∧
      (isoSeq hx r).val.2.2 ≤ (isoSeq hx (r + 1)).val.2.2 ∧
      ((isoSeq hx r).val.2.1 : ℤ) ∣ ((isoSeq hx (r + 1)).val.1 - (isoSeq hx r).val.1) :=
  (isoStep_succ hx (isoSeq hx r).property).choose_spec.2

private lemma isoSeq_le {x : ℤ → α}
    (hx : ∀ (i : ℤ) (k : ℕ), 0 < k → ∃ (j : ℤ) (n : ℕ), 0 < n ∧
      ∀ ℓ : ℤ, |ℓ| ≤ (k : ℤ) → ∀ m : ℤ, x (j + ℓ + m * (n : ℤ)) = x (i + ℓ))
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    (isoSeq hx r₁).val.2.1 ∣ (isoSeq hx r₂).val.2.1 ∧
      (isoSeq hx r₁).val.2.2 ≤ (isoSeq hx r₂).val.2.2 ∧
      ((isoSeq hx r₁).val.2.1 : ℤ) ∣ ((isoSeq hx r₂).val.1 - (isoSeq hx r₁).val.1) := by
  induction r₂, h using Nat.le_induction with
  | base => exact ⟨dvd_rfl, le_rfl, ⟨0, by simp⟩⟩
  | succ k hk ih =>
    obtain ⟨hdvd, hR, hsh⟩ := ih
    obtain ⟨hdvd', hR', hsh'⟩ := isoSeq_step hx k
    refine ⟨dvd_trans hdvd hdvd', le_trans hR hR', ?_⟩
    have hstep : ((isoSeq hx r₁).val.2.1 : ℤ) ∣
        ((isoSeq hx (k + 1)).val.1 - (isoSeq hx k).val.1) :=
      dvd_trans (Int.ofNat_dvd.mpr hdvd) hsh'
    have hsum := dvd_add hstep hsh
    rwa [sub_add_sub_cancel] at hsum

private lemma isoSeq_shift_eq_of_le {x : ℤ → α}
    (hx : ∀ (i : ℤ) (k : ℕ), 0 < k → ∃ (j : ℤ) (n : ℕ), 0 < n ∧
      ∀ ℓ : ℤ, |ℓ| ≤ (k : ℤ) → ∀ m : ℤ, x (j + ℓ + m * (n : ℤ)) = x (i + ℓ))
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {ℓ : ℤ} (hℓ : |ℓ| ≤ ((isoSeq hx r₁).val.2.2 : ℤ)) :
    shift (isoSeq hx r₂).val.1 x ℓ = shift (isoSeq hx r₁).val.1 x ℓ := by
  obtain ⟨q, hq⟩ := (isoSeq_le hx h).2.2
  have hs : (isoSeq hx r₂).val.1 = (isoSeq hx r₁).val.1 + q * ((isoSeq hx r₁).val.2.1 : ℤ) := by
    linarith
  have hper := (isoSeq hx r₁).property.2.2.1 ℓ hℓ q
  rw [shift_apply, shift_apply] at hper ⊢
  rw [hs, show (isoSeq hx r₁).val.1 + q * ((isoSeq hx r₁).val.2.1 : ℤ) + ℓ =
    (isoSeq hx r₁).val.1 + (ℓ + q * ((isoSeq hx r₁).val.2.1 : ℤ)) by ring]
  exact hper

/-- **Gottschalk–Hedlund isochronous criterion**: if every finite centered block of `x : ℤ → α`
recurs along a bi-infinite arithmetic progression in `x`, then `Subshift.hull {x}` is a Toeplitz
subshift. -/
theorem isToeplitz_hull_of_forall_exists_arithProg [TopologicalSpace α] [DiscreteTopology α]
    {x : ℤ → α}
    (hx : ∀ (i : ℤ) (k : ℕ), 0 < k → ∃ (j : ℤ) (n : ℕ), 0 < n ∧
      ∀ ℓ : ℤ, |ℓ| ≤ (k : ℤ) → ∀ m : ℤ, x (j + ℓ + m * (n : ℤ)) = x (i + ℓ)) :
    (Subshift.hull ({x} : Set (ℤ → α))).IsToeplitz := by
  let y : ℤ → α := fun i ↦ shift (isoSeq hx i.natAbs).val.1 x i
  have hy_agree : ∀ (r : ℕ) (ℓ : ℤ), |ℓ| ≤ ((isoSeq hx r).val.2.2 : ℤ) →
      y ℓ = shift (isoSeq hx r).val.1 x ℓ := fun r ℓ hℓ ↦ by
    by_cases hle : r ≤ ℓ.natAbs
    · exact isoSeq_shift_eq_of_le hx hle hℓ
    · have hle' : ℓ.natAbs ≤ r := le_of_not_ge hle
      have hℓ' : |ℓ| ≤ ((isoSeq hx ℓ.natAbs).val.2.2 : ℤ) := by
        have h1 : ℓ.natAbs + 1 ≤ (isoSeq hx ℓ.natAbs).val.2.2 := (isoSeq hx ℓ.natAbs).property.2.1
        have h2 : |ℓ| = (ℓ.natAbs : ℤ) := Int.abs_eq_natAbs ℓ
        omega
      exact (isoSeq_shift_eq_of_le hx hle' hℓ').symm
  have hy_toep : IsToeplitzPoint y := fun i ↦ by
    let r : ℕ := i.natAbs
    refine ⟨(isoSeq hx r).val.2.1, (isoSeq hx r).property.1, fun m ↦ ?_⟩
    let j : ℤ := i + m * ((isoSeq hx r).val.2.1 : ℤ)
    let r' : ℕ := max r j.natAbs
    have hj_bound : |j| ≤ ((isoSeq hx r').val.2.2 : ℤ) := by
      have h1 : r' + 1 ≤ (isoSeq hx r').val.2.2 := (isoSeq hx r').property.2.1
      have h2 : |j| = (j.natAbs : ℤ) := Int.abs_eq_natAbs j
      omega
    have hi_bound : |i| ≤ ((isoSeq hx r).val.2.2 : ℤ) := by
      have h1 : r + 1 ≤ (isoSeq hx r).val.2.2 := (isoSeq hx r).property.2.1
      have h2 : |i| = (r : ℤ) := Int.abs_eq_natAbs i
      omega
    obtain ⟨q, hq⟩ := (isoSeq_le hx (le_max_left r j.natAbs)).2.2
    have hs : (isoSeq hx r').val.1 = (isoSeq hx r).val.1 + q * ((isoSeq hx r).val.2.1 : ℤ) := by
      linarith
    have hper := (isoSeq hx r).property.2.2.1 i hi_bound (q + m)
    rw [hy_agree r' j hj_bound, hy_agree r i hi_bound, shift_apply, shift_apply, hs,
      show (isoSeq hx r).val.1 + q * ((isoSeq hx r).val.2.1 : ℤ) + j =
        (isoSeq hx r).val.1 + (i + (q + m) * ((isoSeq hx r).val.2.1 : ℤ)) by dsimp [j]; ring]
    simpa only [shift_apply] using hper
  have hy_mem : y ∈ Subshift.hull ({x} : Set (ℤ → α)) := by
    rw [mem_hull_singleton_iff]
    intro a n
    let r : ℕ := a.natAbs + n
    refine ⟨(isoSeq hx r).val.1 + a, List.ext_getElem (by simp) fun k hk _ ↦ ?_⟩
    rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
    rw [InfiniteWord.length_biSlice] at hk
    have hbound : |a + (k : ℤ)| ≤ ((isoSeq hx r).val.2.2 : ℤ) := by
      have h1 : r + 1 ≤ (isoSeq hx r).val.2.2 := (isoSeq hx r).property.2.1
      have h2 : |a + (k : ℤ)| ≤ |a| + |(k : ℤ)| := abs_add_le a (k : ℤ)
      have h3 : |a| = (a.natAbs : ℤ) := Int.abs_eq_natAbs a
      have h4 : |(k : ℤ)| = (k : ℤ) := abs_of_nonneg (Nat.cast_nonneg k)
      omega
    rw [hy_agree r (a + (k : ℤ)) hbound, shift_apply, add_assoc]
  have hx_mem : x ∈ Subshift.hull ({y} : Set (ℤ → α)) := by
    rw [mem_hull_singleton_iff]
    intro a n
    let r : ℕ := a.natAbs + n
    obtain ⟨t, ht⟩ := (isoSeq hx r).property.2.2.2
    refine ⟨a + t, List.ext_getElem (by simp) fun k hk _ ↦ ?_⟩
    rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
    rw [InfiniteWord.length_biSlice] at hk
    have hu_bound : |a + (k : ℤ)| ≤ ((r + 1 : ℕ) : ℤ) := by
      have h1 : |a + (k : ℤ)| ≤ |a| + |(k : ℤ)| := abs_add_le a (k : ℤ)
      have h2 : |a| = (a.natAbs : ℤ) := Int.abs_eq_natAbs a
      have h3 : |(k : ℤ)| = (k : ℤ) := abs_of_nonneg (Nat.cast_nonneg k)
      omega
    obtain ⟨hut_bound, hut_eq⟩ := ht (a + (k : ℤ)) hu_bound
    rw [show a + t + (k : ℤ) = (a + (k : ℤ)) + t by ring,
      hy_agree r ((a + (k : ℤ)) + t) hut_bound, hut_eq]
  have hhull_eq : Subshift.hull ({x} : Set (ℤ → α)) = Subshift.hull ({y} : Set (ℤ → α)) :=
    le_antisymm
      (Subshift.hull_le_iff.mpr (singleton_subset_iff.mpr hx_mem))
      (Subshift.hull_le_iff.mpr (singleton_subset_iff.mpr hy_mem))
  exact ⟨y, hy_mem, hy_toep, hhull_eq⟩

/-- Converse of the Gottschalk–Hedlund isochronous criterion: if `Subshift.hull {x}` is a Toeplitz
subshift over a discrete alphabet, then every centered finite block of `x` recurs along a
bi-infinite arithmetic progression in `x`. -/
theorem forall_exists_arithProg_of_isToeplitz_hull [TopologicalSpace α] [DiscreteTopology α]
    {x : ℤ → α} (hT : (Subshift.hull ({x} : Set (ℤ → α))).IsToeplitz) :
    ∀ (i : ℤ) (k : ℕ), 0 < k → ∃ (j : ℤ) (n : ℕ), 0 < n ∧
      ∀ ℓ : ℤ, |ℓ| ≤ (k : ℤ) → ∀ m : ℤ, x (j + ℓ + m * (n : ℤ)) = x (i + ℓ) := by
  obtain ⟨y, _, hy_toep, hhull_eq⟩ := hT
  intro i k _
  have hx_mem : x ∈ Subshift.hull ({y} : Set (ℤ → α)) :=
    hhull_eq ▸ Subshift.subset_hull ({x} : Set (ℤ → α)) rfl
  obtain ⟨a, ha⟩ := (mem_hull_singleton_iff y x).mp hx_mem (i - (k : ℤ)) (2 * k + 1)
  let j₀ : ℤ := a + (k : ℤ)
  have hj₀_eq : ∀ ℓ : ℤ, |ℓ| ≤ (k : ℤ) → y (j₀ + ℓ) = x (i + ℓ) := fun ℓ hℓ ↦ by
    let d : ℕ := (ℓ + (k : ℤ)).toNat
    have hd_lt : d < 2 * k + 1 := by
      have h1 := abs_le.mp hℓ
      omega
    have hd_cast : (d : ℤ) = ℓ + (k : ℤ) := by
      have h1 := abs_le.mp hℓ
      omega
    have h1 : d < (InfiniteWord.biSlice y a (2 * k + 1)).length := by
      rw [InfiniteWord.length_biSlice]; exact hd_lt
    have h2 : d < (InfiniteWord.biSlice x (i - (k : ℤ)) (2 * k + 1)).length := by
      rw [InfiniteWord.length_biSlice]; exact hd_lt
    have hget := congrArg (·[d]?) ha
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice] at hget
    have heq := Option.some.inj hget
    rwa [show a + (d : ℤ) = j₀ + ℓ by dsimp [j₀]; omega,
      show i - (k : ℤ) + (d : ℤ) = i + ℓ by omega] at heq
  obtain ⟨n, hn, hper⟩ := hy_toep.exists_common_period (Finset.Icc (j₀ - (k : ℤ)) (j₀ + (k : ℤ)))
  have hn_pos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
  let A : Fin n → Set (ℤ → α) := fun r ↦
    {z : ℤ → α | ∀ ℓ : ℤ, |ℓ| ≤ (k : ℤ) → ∀ m : ℤ,
      z ((r : ℤ) + ℓ + m * (n : ℤ)) = x (i + ℓ)}
  have hA_closed : ∀ r : Fin n, IsClosed (A r) := fun r ↦ by
    have hEq : A r = ⋂ (ℓ : ℤ) (_ : |ℓ| ≤ (k : ℤ)) (m : ℤ),
        (fun z : ℤ → α ↦ z ((r : ℤ) + ℓ + m * (n : ℤ))) ⁻¹' {x (i + ℓ)} := by
      ext z; simp [A]
    rw [hEq]
    exact isClosed_iInter fun ℓ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun m ↦
      isClosed_singleton.preimage (continuous_apply _)
  let S : Subshift α ℤ :=
    { carrier := ⋃ r : Fin n, A r
      isClosed := isClosed_iUnion_of_finite hA_closed
      mapsTo := fun s z hz ↦ by
        rcases mem_iUnion.mp hz with ⟨r, hr⟩
        let rem : ℤ := ((r : ℤ) - s) % (n : ℤ)
        let q : ℤ := ((r : ℤ) - s) / (n : ℤ)
        have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ hn_pos.ne'
        have hrem_lt : rem < (n : ℤ) := Int.emod_lt_of_pos _ hn_pos
        have hdiv : (n : ℤ) * q + rem = (r : ℤ) - s := Int.mul_ediv_add_emod _ _
        let r' : Fin n := ⟨rem.toNat, by omega⟩
        have hr'_cast : (r' : ℤ) = rem := by dsimp [r']; omega
        refine mem_iUnion.mpr ⟨r', fun ℓ hℓ m ↦ ?_⟩
        rw [shift_apply, hr'_cast,
          show s + (rem + ℓ + m * (n : ℤ)) = (r : ℤ) + ℓ + (m - q) * (n : ℤ) by linarith]
        exact hr ℓ hℓ (m - q) }
  have hyS : y ∈ S := by
    let rem : ℤ := j₀ % (n : ℤ)
    let q : ℤ := j₀ / (n : ℤ)
    have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ hn_pos.ne'
    have hrem_lt : rem < (n : ℤ) := Int.emod_lt_of_pos _ hn_pos
    have hdiv : (n : ℤ) * q + rem = j₀ := Int.mul_ediv_add_emod _ _
    let r : Fin n := ⟨rem.toNat, by omega⟩
    have hr_cast : (r : ℤ) = rem := by dsimp [r]; omega
    refine mem_iUnion.mpr ⟨r, fun ℓ hℓ m ↦ ?_⟩
    have hmem : j₀ + ℓ ∈ Finset.Icc (j₀ - (k : ℤ)) (j₀ + (k : ℤ)) := by
      have h1 := abs_le.mp hℓ
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hr_cast, show rem + ℓ + m * (n : ℤ) = (j₀ + ℓ) + (m - q) * (n : ℤ) by linarith,
      hper (j₀ + ℓ) hmem (m - q), hj₀_eq ℓ hℓ]
  have hxS : x ∈ S := (Subshift.hull_le_iff.mpr (singleton_subset_iff.mpr hyS)) hx_mem
  rcases mem_iUnion.mp hxS with ⟨r, hr⟩
  exact ⟨(r : ℤ), n, hn, hr⟩

/-- **Gottschalk–Hedlund isochronous characterization**: over a discrete alphabet `α`, the closed
shift hull `Subshift.hull {x}` is a Toeplitz subshift if and only if every centered finite block of
`x` recurs along a bi-infinite arithmetic progression in `x`. -/
theorem isToeplitz_hull_iff_forall_exists_arithProg [TopologicalSpace α] [DiscreteTopology α]
    {x : ℤ → α} :
    (Subshift.hull ({x} : Set (ℤ → α))).IsToeplitz ↔
      ∀ (i : ℤ) (k : ℕ), 0 < k → ∃ (j : ℤ) (n : ℕ), 0 < n ∧
        ∀ ℓ : ℤ, |ℓ| ≤ (k : ℤ) → ∀ m : ℤ, x (j + ℓ + m * (n : ℤ)) = x (i + ℓ) :=
  ⟨forall_exists_arithProg_of_isToeplitz_hull, isToeplitz_hull_of_forall_exists_arithProg⟩

end GottschalkHedlund

/-! ### 4. Nontrivial Separation Witnesses over `Bool` -/

section Witnesses

/-- Positive `[Nontrivial]` witness: the period-`2` alternating sequence `i ↦ decide (i % 2 = 0)`
over `Bool` is a Toeplitz point. -/
theorem isToeplitzPoint_altBool : IsToeplitzPoint (fun i : ℤ ↦ decide (i % 2 = 0)) := fun i ↦
  ⟨2, by omega, fun m ↦ by simp only [decide_eq_decide]; omega⟩

/-- Positive `[Nontrivial]` witness: the closed shift hull of the alternating sequence over `Bool`
is a Toeplitz subshift. -/
theorem isToeplitz_hull_altBool :
    (Subshift.hull ({fun i : ℤ ↦ decide (i % 2 = 0)} : Set (ℤ → Bool))).IsToeplitz :=
  isToeplitzPoint_altBool.isToeplitz_hull

/-- Positive `[Nontrivial]` witness: the constant `false` subshift over `Bool` is a Toeplitz
subshift. -/
theorem isToeplitz_hull_const_false :
    (Subshift.hull ({fun _ : ℤ ↦ false} : Set (ℤ → Bool))).IsToeplitz :=
  (isToeplitzPoint_const false).isToeplitz_hull

/-- Negative `[Nontrivial]` witness: the indicator `i ↦ decide (i = 0)` over `Bool` is not a
Toeplitz point. -/
theorem not_isToeplitzPoint_indicatorZero :
    ¬ IsToeplitzPoint (fun i : ℤ ↦ decide (i = 0)) := fun h ↦ by
  obtain ⟨n, hn, hper⟩ := h 0
  have h1 := hper 1
  simp only [zero_add, one_mul, decide_true, decide_eq_true_eq] at h1
  omega

/-- Negative `[Nontrivial]` witness: the closed shift hull of the indicator `i ↦ decide (i = 0)`
over `Bool` is not a Toeplitz subshift (it strictly contains the constant `false` subshift and is
therefore not minimal). -/
theorem not_isToeplitz_hull_indicatorZero :
    ¬ (Subshift.hull ({fun i : ℤ ↦ decide (i = 0)} : Set (ℤ → Bool))).IsToeplitz := fun hT ↦ by
  let x : ℤ → Bool := fun i ↦ decide (i = 0)
  let c : ℤ → Bool := fun _ ↦ false
  have hmin := (Subshift.isMinimalSubset_restrictShift_iff_forall_subshift
    (Subshift.hull ({x} : Set (ℤ → Bool)))).mp hT.isMinimalSubset_restrictShift
  have hc_mem : c ∈ Subshift.hull ({x} : Set (ℤ → Bool)) := by
    rw [mem_hull_singleton_iff]
    intro a n
    refine ⟨1, List.ext_getElem (by simp) fun k _ _ ↦ ?_⟩
    rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
    dsimp [x, c]
    simp [show (1 : ℤ) + (k : ℤ) ≠ 0 by omega]
  have heq : Subshift.hull ({c} : Set (ℤ → Bool)) = Subshift.hull ({x} : Set (ℤ → Bool)) :=
    hmin.2 (Subshift.hull ({c} : Set (ℤ → Bool))) ⟨c, Subshift.subset_hull _ rfl⟩
      (Subshift.hull_le_iff.mpr (singleton_subset_iff.mpr hc_mem))
  have hx_in_c : x ∈ Subshift.hull ({c} : Set (ℤ → Bool)) :=
    heq.symm ▸ Subshift.subset_hull ({x} : Set (ℤ → Bool)) rfl
  obtain ⟨j, hj⟩ := (mem_hull_singleton_iff c x).mp hx_in_c 0 1
  simp [InfiniteWord.biSlice_one, x, c] at hj

end Witnesses

end SymbolicDynamics.FullShift
