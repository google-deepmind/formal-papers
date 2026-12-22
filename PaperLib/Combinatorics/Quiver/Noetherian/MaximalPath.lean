module

public import PaperLib.Combinatorics.Quiver.InfinitePath
public import PaperLib.Combinatorics.Quiver.Noetherian.Basic
public import Mathlib.Data.List.TFAE

import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Tactic.TFAE

/-!
# Maximal Outgoing Paths, Krause's Characterization, and Cycle Out-Degree Bounds

This module develops maximal outgoing paths, prefix extension, Krause's three-way characterization
of Noetherian outgoing path posets, cycle-reachability out-degree bounds, and oriented cycle
membership for arbitrary universe-polymorphic quivers (`Quiver.{v} V`):

1. **Finite prefixes of infinite rays (`Quiver.InfinitePath.prefixOutPath`)**: antitone embedding of
   prefixes of an infinite ray into `Quiver.OutPath V x`, recovery from `prependPath`, and ray
   extensionality by finite prefixes.
2. **Maximal outgoing paths (`Quiver.MaximalOutPath V x`)**: finite sink-ending paths plus
   infinite rays starting at `x`, prefix relation `HasPrefix`, prefix extensionality, and
   `Quiver.OutPath.exists_maximalOutPath_hasPrefix`.
3. **Three-way Noetherian equivalence (`Quiver.tfae_isNoetherianPoset_outPath`)**: equivalence
   between `Order.IsNoetherianPoset (OutPath V x)`, local star finiteness plus finite branching,
   and finiteness of `MaximalOutPath V x`.
4. **Cycle-reachability out-degree bound and oriented cycles
   (`Quiver.subsingleton_star_of_reachable_of_cycle`, `Quiver.LiesOnOrientedCycle`)**: every
   vertex reachable from a vertex lying on an oriented cycle has out-degree at most `1` when
   `OutPath V x` is Noetherian.

## Main declarations

* `Quiver.InfinitePath.prefixOutPath`, `Quiver.InfinitePath.prefixOutPath_antitone`,
  `Quiver.InfinitePath.prefixOutPath_prependPath`, `Quiver.InfinitePath.ext_of_prefixOutPath`.
* `Quiver.MaximalOutPath`, `Quiver.MaximalOutPath.equivSum`, `Quiver.MaximalOutPath.HasPrefix`,
  `Quiver.MaximalOutPath.ext_hasPrefix`, `Quiver.OutPath.exists_maximalOutPath_hasPrefix`.
* `Quiver.tfae_isNoetherianPoset_outPath`,
  `Quiver.isNoetherianPoset_outPath_iff_finite_star_and_branching`,
  `Quiver.isNoetherianPoset_outPath_iff_finite_maximalOutPath`,
  `Quiver.finite_star_and_branching_iff_finite_maximalOutPath`,
  `Quiver.isLeftNoetherian_iff_forall_finite_maximalOutPath`,
  `Quiver.isNoetherianPoset_outPath_iff_natCard_star_eventually_le_one`.
* `Quiver.subsingleton_star_of_reachable_of_cycle`, `Quiver.LiesOnOrientedCycle`,
  `Quiver.Path.IsCycle.liesOnOrientedCycle`, `Quiver.hasCycle_iff_exists_liesOnOrientedCycle`,
  `Quiver.LiesOnOrientedCycle.of_comp`, `Prefunctor.liesOnOrientedCycle`.
-/

@[expose] public section

universe u v u₁ v₁ u₂ v₂

namespace Quiver

namespace InfinitePath

variable {V : Type u} [Quiver.{v} V]

/-- The `n`-th finite prefix of an infinite ray `γ` with `hγ : γ.head = x`, packaged as an element
of `OutPath V x`. -/
def prefixOutPath (γ : InfinitePath V) {x : V} (hγ : γ.head = x) (n : ℕ) : OutPath V x :=
  ⟨γ.vertex n, (γ.prefixPath n).cast hγ rfl⟩

lemma prefixOutPath_def (γ : InfinitePath V) {x : V} (hγ : γ.head = x) (n : ℕ) :
    γ.prefixOutPath hγ n = ⟨γ.vertex n, (γ.prefixPath n).cast hγ rfl⟩ := rfl

@[simp, grind =] lemma prefixOutPath_target (γ : InfinitePath V) {x : V} (hγ : γ.head = x)
    (n : ℕ) : (γ.prefixOutPath hγ n).target = γ.vertex n := rfl

@[simp, grind =] lemma prefixOutPath_path (γ : InfinitePath V) {x : V} (hγ : γ.head = x) (n : ℕ) :
    (γ.prefixOutPath hγ n).path = (γ.prefixPath n).cast hγ rfl := rfl

@[grind =] lemma length_prefixOutPath (γ : InfinitePath V) {x : V} (hγ : γ.head = x)
    (n : ℕ) : (γ.prefixOutPath hγ n).path.length = n := by
  have hv : γ.vertex 0 = x := hγ; subst hv; exact γ.length_prefixPath n

@[simp] lemma prefixOutPath_zero (γ : InfinitePath V) {x : V} (hγ : γ.head = x) :
    γ.prefixOutPath hγ 0 = ⊤ := by
  have hv : γ.vertex 0 = x := hγ; ext; · exact hv
  · subst hv; rfl

lemma prefixOutPath_succ (γ : InfinitePath V) {x : V} (hγ : γ.head = x) (n : ℕ) :
    γ.prefixOutPath hγ (n + 1) = (γ.prefixOutPath hγ n).cons (γ.arrow n) := by
  have hv : γ.vertex 0 = x := hγ; subst hv; ext <;> rfl

/-- `n ↦ γ.prefixOutPath hγ n` is antitone from `ℕ` into `OutPath V x`. -/
theorem prefixOutPath_antitone (γ : InfinitePath V) {x : V} (hγ : γ.head = x) :
    Antitone (γ.prefixOutPath hγ) := fun _ _ hmn ↦ by
  have hv : γ.vertex 0 = x := hγ; subst hv
  exact ⟨γ.segmentPath hmn, (γ.prefixPath_comp_segmentPath hmn).symm⟩

/-- The bundled arrow list of `γ.prefixOutPath hγ n` coincides with
`(γ.prefixPath n).toTotalList`. -/
theorem toTotalList_prefixOutPath (γ : InfinitePath V) {x : V} (hγ : γ.head = x)
    (n : ℕ) : (γ.prefixOutPath hγ n).path.toTotalList = (γ.prefixPath n).toTotalList := by
  have hv : γ.vertex 0 = x := hγ; subst hv; rfl

/-- Every vertex appearing in `(γ.prefixPath n).vertices` lies in `Set.range γ.vertex`. -/
theorem mem_range_vertex_of_mem_vertices_prefixPath (γ : InfinitePath V) :
    ∀ (n : ℕ) {w : V}, w ∈ (γ.prefixPath n).vertices → w ∈ Set.range γ.vertex
  | 0, w, hw => by
    simp only [prefixPath_zero, Path.vertices_nil, List.mem_singleton] at hw
    exact ⟨0, hw.symm⟩
  | n + 1, w, hw => by
    rw [prefixPath_succ, Path.mem_vertices_cons] at hw
    rcases hw with hw | rfl
    · exact mem_range_vertex_of_mem_vertices_prefixPath γ n hw
    · exact ⟨n + 1, rfl⟩

private lemma toTotalList_cons_prefixPath_succ (γ : InfinitePath V) {u : V} (e : u ⟶ γ.vertex 0) :
    ∀ k : ℕ, ((γ.cons e).prefixPath (k + 1)).toTotalList =
      [⟨u, γ.vertex 0, e⟩] ++ (γ.prefixPath k).toTotalList
  | 0 => by simp
  | k + 1 => by
    rw [prefixPath_succ (γ.cons e) (k + 1), prefixPath_succ γ k,
      Path.toTotalList_cons, Path.toTotalList_cons]
    change ((γ.cons e).prefixPath (k + 1)).toTotalList ++
        [⟨γ.vertex k, γ.vertex (k + 1), γ.arrow k⟩] =
      [⟨u, γ.vertex 0, e⟩] ++
        ((γ.prefixPath k).toTotalList ++ [⟨γ.vertex k, γ.vertex (k + 1), γ.arrow k⟩])
    rw [toTotalList_cons_prefixPath_succ γ e k, List.append_assoc]

private lemma toTotalList_prefixPath_prependPath :
    ∀ {u v : V} (p : Path u v) (γ : InfinitePath V) (h : v = γ.vertex 0) (k : ℕ),
      ((γ.prependPath (h ▸ p)).prefixPath (p.length + k)).toTotalList =
        p.toTotalList ++ (γ.prefixPath k).toTotalList
  | _, _, .nil, γ, h, k => by
    subst h
    simp only [prependPath_nil, Path.length_nil, Path.toTotalList_nil, List.nil_append]
    rw [Nat.zero_add]
  | _, _, .cons q f, γ, h, k => by
    subst h
    change (((γ.cons f).prependPath q).prefixPath ((q.length + 1) + k)).toTotalList =
      (q.cons f).toTotalList ++ (γ.prefixPath k).toTotalList
    rw [Nat.add_assoc, Nat.one_add, toTotalList_prefixPath_prependPath q (γ.cons f) rfl (k + 1),
      toTotalList_cons_prefixPath_succ γ f k, Path.toTotalList_cons, List.append_assoc]

/-- Taking the `p.length`-th prefix of `γ.prependPath p` recovers `p`. -/
@[simp] theorem prefixOutPath_prependPath (γ : InfinitePath V) {x : V} (p : Path x (γ.vertex 0)) :
    (γ.prependPath p).prefixOutPath (γ.head_prependPath p) p.length = ⟨γ.vertex 0, p⟩ := by
  apply OutPath.ext_of_toTotalList; rw [toTotalList_prefixOutPath]
  simpa using toTotalList_prefixPath_prependPath p γ rfl 0

/-- Two infinite rays starting at `x` with equal finite prefixes `prefixOutPath` are equal. -/
theorem ext_of_prefixOutPath {γ₁ γ₂ : InfinitePath V} {x : V} (h₁ : γ₁.head = x)
    (h₂ : γ₂.head = x) (h : ∀ n : ℕ, γ₁.prefixOutPath h₁ n = γ₂.prefixOutPath h₂ n) :
    γ₁ = γ₂ := by
  refine ext_of_heq (fun n ↦ congrArg OutPath.target (h n)) fun n ↦ ?_
  have hlist₁ := congrArg (fun p : OutPath V x ↦ p.path.toTotalList) (h (n + 1))
  have hlist₀ := congrArg (fun p : OutPath V x ↦ p.path.toTotalList) (h n)
  rw [toTotalList_prefixOutPath, toTotalList_prefixOutPath] at hlist₁ hlist₀
  rw [prefixPath_succ, prefixPath_succ, Path.toTotalList_cons, Path.toTotalList_cons, hlist₀]
    at hlist₁
  have hlast := List.append_cancel_left hlist₁
  simp only [List.cons.injEq, and_true, Total.mk.injEq] at hlast
  exact hlast.2.2

end InfinitePath

/-- A *maximal outgoing path* starting at `x : V`: either a finite outgoing path `p : OutPath V x`
whose terminal vertex `p.target` is a sink (`TauCeti.Quiver.IsSink p.target`), or an infinite
directed ray `γ : InfinitePath V` with initial vertex `γ.head = x`. -/
inductive MaximalOutPath (V : Type u) [Quiver.{v} V] (x : V) : Type (max u v)
  /-- A finite outgoing path starting at `x` and ending at a sink vertex. -/
  | ofSink (p : OutPath V x) (hp : TauCeti.Quiver.IsSink p.target) : MaximalOutPath V x
  /-- An infinite directed ray starting at `x`. -/
  | ofRay (γ : InfinitePath V) (hγ : γ.head = x) : MaximalOutPath V x

namespace MaximalOutPath

variable {V : Type u} [Quiver.{v} V] {x : V}

/-- Canonical equivalence between `MaximalOutPath V x` and the disjoint union of sink-ending
outgoing paths at `x` and infinite rays with head `x`. -/
@[simps] def equivSum (V : Type u) [Quiver.{v} V] (x : V) :
    MaximalOutPath V x ≃
      {p : OutPath V x // TauCeti.Quiver.IsSink p.target} ⊕
        {γ : InfinitePath V // γ.head = x} where
  toFun | .ofSink p hp => .inl ⟨p, hp⟩ | .ofRay γ hγ => .inr ⟨γ, hγ⟩
  invFun | .inl ⟨p, hp⟩ => .ofSink p hp | .inr ⟨γ, hγ⟩ => .ofRay γ hγ
  left_inv m := by cases m <;> rfl
  right_inv s := by rcases s with ⟨p, hp⟩ | ⟨γ, hγ⟩ <;> rfl

/-- A finite outgoing path `p : OutPath V x` is a *prefix* of `m : MaximalOutPath V x` if
`m = ofSink q hq` with `q ≤ p`, or `m = ofRay γ hγ` with `γ.prefixOutPath hγ p.path.length = p`. -/
def HasPrefix (m : MaximalOutPath V x) (p : OutPath V x) : Prop :=
  match m with
  | .ofSink q _ => q ≤ p
  | .ofRay γ hγ => γ.prefixOutPath hγ p.path.length = p

lemma hasPrefix_def (m : MaximalOutPath V x) (p : OutPath V x) :
    m.HasPrefix p = match m with
      | .ofSink q _ => q ≤ p
      | .ofRay γ hγ => γ.prefixOutPath hγ p.path.length = p := rfl

@[simp, grind =] theorem hasPrefix_ofSink_iff {q : OutPath V x}
    {hq : TauCeti.Quiver.IsSink q.target} {p : OutPath V x} :
    (ofSink q hq).HasPrefix p ↔ q ≤ p := Iff.rfl

@[simp, grind =] theorem hasPrefix_ofRay_iff {γ : InfinitePath V} {hγ : γ.head = x}
    {p : OutPath V x} :
    (ofRay γ hγ).HasPrefix p ↔ γ.prefixOutPath hγ p.path.length = p := Iff.rfl

@[simp] theorem hasPrefix_top (m : MaximalOutPath V x) : m.HasPrefix ⊤ := by
  cases m with | ofSink _ _ => exact le_top | ofRay γ hγ => exact γ.prefixOutPath_zero hγ

/-- Upward closure of `m.HasPrefix` in `OutPath V x`: if `m` extends `p` and `p ≤ q`, then `m`
extends `q`. -/
theorem HasPrefix.of_le {m : MaximalOutPath V x} {p q : OutPath V x} (hm : m.HasPrefix p)
    (hpq : p ≤ q) : m.HasPrefix q := by
  cases m with
  | ofSink r _ => exact le_trans hm hpq
  | ofRay γ hγ =>
    simp only [hasPrefix_ofRay_iff] at hm ⊢
    have h₁ : p ≤ γ.prefixOutPath hγ q.path.length :=
      hm ▸ γ.prefixOutPath_antitone hγ (OutPath.length_le_of_le hpq)
    exact OutPath.eq_of_le_of_length_eq
      (OutPath.le_of_ge_of_ge_of_length_le hpq h₁ (γ.length_prefixOutPath hγ q.path.length).ge)
      (γ.length_prefixOutPath hγ q.path.length)

/-- Two prefixes `q₁, q₂` of a common maximal outgoing path `m` are comparable by length. -/
theorem le_of_hasPrefix_of_hasPrefix_of_length_le {m : MaximalOutPath V x} {q₁ q₂ : OutPath V x}
    (h₁ : m.HasPrefix q₁) (h₂ : m.HasPrefix q₂) (hlen : q₁.path.length ≤ q₂.path.length) :
    q₂ ≤ q₁ := by
  cases m with
  | ofSink r _ => exact OutPath.le_of_ge_of_ge_of_length_le h₁ h₂ hlen
  | ofRay γ hγ =>
    simp only [hasPrefix_ofRay_iff] at h₁ h₂; rw [← h₁, ← h₂]
    exact γ.prefixOutPath_antitone hγ hlen

/-- Extensionality of `MaximalOutPath V x` by finite prefixes. -/
theorem ext_hasPrefix {m₁ m₂ : MaximalOutPath V x}
    (h : ∀ p : OutPath V x, m₁.HasPrefix p ↔ m₂.HasPrefix p) : m₁ = m₂ := by
  cases m₁ with
  | ofSink q₁ hq₁ =>
    cases m₂ with
    | ofSink q₂ _ =>
      obtain rfl : q₁ = q₂ := le_antisymm ((h q₂).mpr le_rfl) ((h q₁).mp le_rfl); rfl
    | ofRay γ hγ =>
      have ht := congrArg OutPath.target ((h q₁).mp le_rfl)
      exact False.elim ((isSink_iff_isEmpty_star.mp hq₁).false
        ⟨γ.vertex (q₁.path.length + 1), (γ.arrow q₁.path.length).cast ht rfl⟩)
  | ofRay γ₁ hγ₁ =>
    cases m₂ with
    | ofSink q₂ hq₂ =>
      have ht := congrArg OutPath.target ((h q₂).mpr le_rfl)
      exact False.elim ((isSink_iff_isEmpty_star.mp hq₂).false
        ⟨γ₁.vertex (q₂.path.length + 1), (γ₁.arrow q₂.path.length).cast ht rfl⟩)
    | ofRay γ₂ hγ₂ =>
      have hpref : ∀ n : ℕ, γ₁.prefixOutPath hγ₁ n = γ₂.prefixOutPath hγ₂ n := fun n ↦ by
        have hself : (ofRay γ₁ hγ₁).HasPrefix (γ₁.prefixOutPath hγ₁ n) := by
          rw [hasPrefix_ofRay_iff, InfinitePath.length_prefixOutPath]
        have h₂ := (h _).mp hself
        rw [hasPrefix_ofRay_iff, InfinitePath.length_prefixOutPath] at h₂; exact h₂.symm
      obtain rfl := InfinitePath.ext_of_prefixOutPath hγ₁ hγ₂ hpref; rfl

end MaximalOutPath

/-- **Maximal-path extension**: every finite outgoing path `p : OutPath V x` extends to at least one
maximal outgoing path `m : MaximalOutPath V x`. -/
theorem OutPath.exists_maximalOutPath_hasPrefix {V : Type u} [Quiver.{v} V] {x : V}
    (p : OutPath V x) : ∃ m : MaximalOutPath V x, m.HasPrefix p := by
  classical
  rcases p with ⟨pt, pp⟩
  by_cases hsink : ∃ (z : V) (r : Path pt z), TauCeti.Quiver.IsSink z
  · obtain ⟨z, r, hz⟩ := hsink
    exact ⟨.ofSink (OutPath.comp ⟨pt, pp⟩ r) hz, OutPath.comp_le_self ⟨pt, pp⟩ r⟩
  · push Not at hsink
    let step : ∀ w : {z : V // Reachable pt z}, Star w.val := fun w ↦
      Classical.choice (not_isSink_iff_nonempty_star.mp (let ⟨r⟩ := w.property; hsink w.val r))
    let vSeq : ℕ → {z : V // Reachable pt z} := fun n ↦
      Nat.rec ⟨pt, Reachable.refl _⟩ (fun _ w ↦ ⟨(step w).1, w.property.trans
          (step w).2.reachable⟩) n
    let γ : InfinitePath V := ⟨fun n ↦ (vSeq n).val, fun n ↦ (step (vSeq n)).2⟩
    exact ⟨.ofRay (γ.prependPath pp) (γ.head_prependPath pp), γ.prefixOutPath_prependPath pp⟩

/-- Split a positive-length path `r : Path a b` at its first outgoing arrow `e : a ⟶ y`. -/
theorem Path.exists_toPath_comp_of_length_pos {V : Type u} [Quiver.{v} V] {a b : V} {r : Path a b}
    (hr : 0 < r.length) : ∃ (y : V) (e : a ⟶ y) (r' : Path y b), r = e.toPath.comp r' := by
  induction r with
  | nil => simp at hr
  | @cons c d q f ih =>
    rcases Nat.eq_zero_or_pos q.length with hq0 | hqpos
    · obtain rfl := q.eq_of_length_zero hq0; obtain rfl := q.eq_nil_of_length_zero hq0
      exact ⟨d, f, Path.nil, rfl⟩
    · obtain ⟨y, e, r', hq⟩ := ih hqpos; exact ⟨y, e, r'.cons f, by rw [hq, Path.comp_cons]⟩

/-- When `u = v` and `Star v` is a subsingleton, any arrow `e : u ⟶ w` gives the same `Total V`
element as any `s : Star v`. -/
theorem star_total_eq_of_subsingleton {V : Type u} [Quiver.{v} V] {u v : V} (huv : u = v)
    {w : V} (e : u ⟶ w) [Subsingleton (Star v)] (s : Star v) :
    (⟨u, w, e⟩ : Total V) = ⟨v, s.1, s.2⟩ := by
  subst huv; obtain ⟨rfl, hheq⟩ := Sigma.mk.inj (Subsingleton.elim (⟨w, e⟩ : Star u) s)
  obtain rfl := eq_of_heq hheq; rfl

section MaximalPathEquivalence

variable {V : Type u} [Quiver.{v} V]

private lemma cons_star_injective {x : V} (p : OutPath V x) :
    Function.Injective (fun s : Star p.target ↦ p.cons s.2) := by
  intro ⟨y₁, e₁⟩ ⟨y₂, e₂⟩ h
  have hlist := congrArg (fun q : OutPath V x ↦ q.path.toTotalList) h
  rw [OutPath.toTotalList_cons, OutPath.toTotalList_cons] at hlist
  have hlast := List.append_cancel_left hlist
  simp only [List.cons.injEq, and_true, Total.mk.injEq] at hlast
  exact Sigma.ext hlast.2.1 hlast.2.2

private lemma finite_star_and_branching_of_isNoetherianPoset {x : V}
    (h : Order.IsNoetherianPoset (OutPath V x)) :
    (∀ p : OutPath V x, Finite (Star p.target)) ∧
      {p : OutPath V x | Nontrivial (Star p.target)}.Finite := by
  have hstar : ∀ p : OutPath V x, Finite (Star p.target) := fun p ↦ by
    let f : Star p.target → OutPath V x := fun s ↦ p.cons s.2
    have hanti : IsAntichain (· ≤ ·) (Set.range f) := by
      rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ hne hle
      exact hne (OutPath.eq_of_le_of_length_eq hle (by simp [f]))
    have : Finite (Set.range f) := (h.finite_of_isAntichain hanti).to_subtype
    exact Finite.of_injective (Set.rangeFactorization f)
      (fun _ _ hs ↦ cons_star_injective p (congrArg Subtype.val hs))
  refine ⟨hstar, ?_⟩
  by_contra hinf
  have : Infinite {p : OutPath V x // Nontrivial (Star p.target)} := Set.infinite_coe_iff.mpr hinf
  let seq : ℕ ↪ {p : OutPath V x // Nontrivial (Star p.target)} := Infinite.natEmbedding _
  obtain ⟨ν, hν, hanti_seq⟩ := h.exists_strictMono_antitone (fun n ↦ (seq n).val)
  let q : ℕ → {p : OutPath V x // Nontrivial (Star p.target)} := fun k ↦ seq (ν k)
  have hq_lt : ∀ k : ℕ, (q (k + 1)).val < (q k).val := fun k ↦
    lt_of_le_of_ne (hanti_seq (Nat.lt_succ_self k)) fun heq ↦
      (Nat.succ_ne_self k) (hν.injective (seq.injective (Subtype.ext heq)))
  have hstep : ∀ k : ℕ, ∃ s : Star (q k).val.target, (q (k + 1)).val ≤ (q k).val.cons s.2 :=
      fun k ↦ by
    obtain ⟨r, hrpos, hr⟩ := OutPath.lt_iff_exists_pos.mp (hq_lt k)
    obtain ⟨y, e, r', rfl⟩ := Path.exists_toPath_comp_of_length_pos hrpos
    exact ⟨⟨y, e⟩, r', by rw [hr, ← Path.comp_assoc]; rfl⟩
  choose eStar heStar using hstep
  choose bStar hbStar using fun k ↦ @exists_ne (Star (q k).val.target) (q k).property (eStar k)
  let u : ℕ → OutPath V x := fun k ↦ (q k).val.cons (bStar k).2
  have hu_len : ∀ ⦃i j : ℕ⦄, i < j → (u i).path.length < (u j).path.length := fun i j hij ↦ by
    have h₁ : (u i).path.length ≤ (q (i + 1)).val.path.length := by
      simpa [u] using OutPath.length_le_of_le (heStar i)
    have h₂ : (q (i + 1)).val.path.length ≤ (q j).val.path.length := by
      rcases (Nat.add_one_le_iff.mpr hij).eq_or_lt with heq | hlt
      · rw [heq]
      · exact OutPath.length_le_of_le (hanti_seq hlt)
    have h₃ : (q j).val.path.length < (u j).path.length := by simp [u]
    omega
  have hu_inj : Function.Injective u := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (congrArg (fun p ↦ p.path.length) hij) (ne_of_lt (hu_len hlt))
    · rfl
    · exact absurd (congrArg (fun p ↦ p.path.length) hij) (ne_of_gt (hu_len hgt))
  have hu_anti : IsAntichain (· ≤ ·) (Set.range u) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hle
    rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg u h)) with hij | hji
    · exact absurd (hu_len hij) (not_lt_of_ge (OutPath.length_le_of_le hle))
    · have hqj : u i ≤ (q (j + 1)).val := by
        refine le_trans ((q i).val.cons_le_self (bStar i).2) ?_
        rcases (Nat.add_one_le_iff.mpr hji).eq_or_lt with heq | hlt
        · rw [heq]
        · exact hanti_seq hlt
      have heq_cons : (q j).val.cons (bStar j).2 = (q j).val.cons (eStar j).2 :=
        OutPath.eq_of_le_of_length_eq (OutPath.le_of_ge_of_ge_of_length_le
          (le_trans hqj (heStar j)) hle (by simp)) (by simp)
      exact hbStar j (cons_star_injective (q j).val heq_cons)
  have : Finite (Set.range u) := (h.finite_of_isAntichain hu_anti).to_subtype
  have : Finite ℕ := Finite.of_injective (Set.rangeFactorization u)
    (fun _ _ hij ↦ hu_inj (congrArg Subtype.val hij))
  exact not_finite ℕ

private noncomputable def nextArrow? {x : V} (m : MaximalOutPath V x) (q : OutPath V x) :
    Option (Star q.target) := by
  classical
  exact if h : ∃ s : Star q.target, m.HasPrefix (q.cons s.2) then some (Classical.choose h)
    else none

private lemma hasPrefix_cons_unique {x : V} {m : MaximalOutPath V x} {q : OutPath V x}
    {s₁ s₂ : Star q.target} (h₁ : m.HasPrefix (q.cons s₁.2)) (h₂ : m.HasPrefix (q.cons s₂.2)) :
    s₁ = s₂ :=
  cons_star_injective q <| OutPath.eq_of_le_of_length_eq
    (MaximalOutPath.le_of_hasPrefix_of_hasPrefix_of_length_le h₂ h₁ (by simp)) (by simp)

private lemma nextArrow?_eq_some_iff {x : V} {m : MaximalOutPath V x} {q : OutPath V x}
    {s : Star q.target} : nextArrow? m q = some s ↔ m.HasPrefix (q.cons s.2) := by
  classical
  dsimp [nextArrow?]; split_ifs with h
  · refine ⟨fun hs ↦ ?_,
      fun hs ↦ congrArg some (hasPrefix_cons_unique (Classical.choose_spec h) hs)⟩
    obtain rfl := Option.some.inj hs; exact Classical.choose_spec h
  · exact ⟨fun hs ↦ False.elim hs, fun hs ↦ False.elim (h ⟨s, hs⟩)⟩

private lemma hasPrefix_cons_of_subsingleton_star {x : V} {m : MaximalOutPath V x}
    {q : OutPath V x} (hm : m.HasPrefix q) [Subsingleton (Star q.target)] (s : Star q.target) :
    m.HasPrefix (q.cons s.2) := by
  cases m with
  | ofSink r hr =>
    obtain ⟨u, hu⟩ := hm
    rcases Nat.eq_zero_or_pos u.length with hu0 | hupos
    · exact False.elim ((isSink_iff_isEmpty_star.mp (u.eq_of_length_zero hu0 ▸ hr)).false s)
    · obtain ⟨y, e, u', rfl⟩ := Path.exists_toPath_comp_of_length_pos hupos
      have hse : (⟨y, e⟩ : Star q.target) = s := Subsingleton.elim _ _
      rcases s with ⟨sy, se⟩; obtain ⟨rfl, hheq⟩ := Sigma.mk.inj hse
      obtain rfl : e = se := eq_of_heq hheq; exact ⟨u', by rw [hu, ← Path.comp_assoc]; rfl⟩
  | ofRay γ hγ =>
    simp only [MaximalOutPath.hasPrefix_ofRay_iff] at hm ⊢
    apply OutPath.ext_of_toTotalList
    have hlist := congrArg (fun p : OutPath V x ↦ p.path.toTotalList) hm
    rw [InfinitePath.toTotalList_prefixOutPath] at hlist
    have ht : γ.vertex q.path.length = q.target := congrArg OutPath.target hm
    have hlen : (q.cons s.2).path.length = q.path.length + 1 := by simp
    rw [InfinitePath.toTotalList_prefixOutPath, hlen, InfinitePath.prefixPath_succ,
      Path.toTotalList_cons, OutPath.toTotalList_cons, hlist,
      star_total_eq_of_subsingleton ht (γ.arrow q.path.length) s]

private lemma finite_maximalOutPath_of_finite_star_and_branching {x : V}
    (hstar : ∀ p : OutPath V x, Finite (Star p.target))
    (hbranch : {p : OutPath V x | Nontrivial (Star p.target)}.Finite) :
    Finite (MaximalOutPath V x) := by
  let B := {p : OutPath V x // Nontrivial (Star p.target)}
  have : Finite B := hbranch.to_subtype
  have : ∀ b : B, Finite (Option (Star b.val.target)) := fun b ↦ by
    have := hstar b.val
    infer_instance
  let Φ : MaximalOutPath V x → ∀ b : B, Option (Star b.val.target) := fun m b ↦ nextArrow? m b.val
  refine Finite.of_injective Φ fun m₁ m₂ hΦ ↦ MaximalOutPath.ext_hasPrefix ?_
  suffices ∀ (n : ℕ) (p : OutPath V x), p.path.length = n →
      (m₁.HasPrefix p ↔ m₂.HasPrefix p) from fun p ↦ this p.path.length p rfl
  intro n; induction n with
  | zero => intro p hp0; obtain rfl : p = ⊤ := OutPath.eq_top_iff_length_eq_zero.mpr hp0; simp
  | succ n ih =>
    intro p hplen; rcases p with ⟨pt, pp⟩
    cases pp with
    | nil => simp at hplen
    | @cons qt _ qp e =>
      let q : OutPath V x := ⟨qt, qp⟩; let s : Star q.target := ⟨pt, e⟩
      change m₁.HasPrefix (q.cons s.2) ↔ m₂.HasPrefix (q.cons s.2)
      have ihq : m₁.HasPrefix q ↔ m₂.HasPrefix q := ih q (Nat.succ.inj hplen)
      by_cases hnt : Nontrivial (Star q.target)
      · have hb : nextArrow? m₁ q = nextArrow? m₂ q := congrFun hΦ ⟨q, hnt⟩
        rw [← nextArrow?_eq_some_iff, ← nextArrow?_eq_some_iff, hb]
      · have : Subsingleton (Star q.target) := not_nontrivial_iff_subsingleton.mp hnt
        exact ⟨fun h₁ ↦ hasPrefix_cons_of_subsingleton_star
            (ihq.mp (h₁.of_le (q.cons_le_self s.2))) s,
          fun h₂ ↦ hasPrefix_cons_of_subsingleton_star
            (ihq.mpr (h₂.of_le (q.cons_le_self s.2))) s⟩

private lemma isNoetherianPoset_of_finite_maximalOutPath {x : V}
    (hfin : Finite (MaximalOutPath V x)) : Order.IsNoetherianPoset (OutPath V x) := by
  classical
  rw [Order.isNoetherianPoset_iff_forall_isFG]; intro I
  let _ := Fintype.ofFinite (MaximalOutPath V x)
  let M : Finset (MaximalOutPath V x) := Finset.univ.filter fun m ↦ ∃ p ∈ I, m.HasPrefix p
  have hex : ∀ m ∈ M, ∃ n : ℕ, ∃ p ∈ I, m.HasPrefix p ∧ p.path.length = n := fun m hm ↦ by
    obtain ⟨p, hpI, hmp⟩ := (Finset.mem_filter.mp hm).2; exact ⟨p.path.length, p, hpI, hmp, rfl⟩
  let pick (m : {m // m ∈ M}) : OutPath V x :=
      Classical.choose (Nat.find_spec (hex m.val m.property))
  have hpick_spec (m : {m // m ∈ M}) :
      pick m ∈ I ∧ m.val.HasPrefix (pick m) ∧
          (pick m).path.length = Nat.find (hex m.val m.property) :=
    Classical.choose_spec (Nat.find_spec (hex m.val m.property))
  obtain ⟨p₀, hp₀I⟩ := I.nonempty
  obtain ⟨m₀, hm₀⟩ := p₀.exists_maximalOutPath_hasPrefix
  have hm₀M : m₀ ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₀, hp₀I, hm₀⟩
  let S : Finset (OutPath V x) := Finset.univ.image pick
  have hSne : S.Nonempty := ⟨pick ⟨m₀, hm₀M⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  refine Order.PosetIdeal.isFG_iff_exists_spanFinset.mpr ⟨S, hSne, le_antisymm ?_ ?_⟩
  · rw [Order.PosetIdeal.spanFinset_le_iff]
    intro q hq; obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hq; exact (hpick_spec m).1
  · intro p hpI
    obtain ⟨m, hmp⟩ := p.exists_maximalOutPath_hasPrefix
    have hmM : m ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hpI, hmp⟩
    let mm : {m // m ∈ M} := ⟨m, hmM⟩
    have hmin : (pick mm).path.length ≤ p.path.length := by
      rw [(hpick_spec mm).2.2]; exact Nat.find_min' (hex m hmM) ⟨p, hpI, hmp, rfl⟩
    exact Order.PosetIdeal.mem_spanFinset_iff.mpr
      ⟨pick mm, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        MaximalOutPath.le_of_hasPrefix_of_hasPrefix_of_length_le (hpick_spec mm).2.1 hmp hmin⟩

/-- **Three-way characterization of Noetherian outgoing path posets**: for any quiver `V` and vertex
`x : V`, the following are equivalent:
1. `Order.IsNoetherianPoset (OutPath V x)`;
2. `Star p.target` is finite for every `p : OutPath V x`, and
   `{p : OutPath V x | Nontrivial (Star p.target)}` is finite;
3. `MaximalOutPath V x` is finite. -/
theorem tfae_isNoetherianPoset_outPath (x : V) :
    List.TFAE
      [Order.IsNoetherianPoset (OutPath V x),
       (∀ p : OutPath V x, Finite (Star p.target)) ∧
         {p : OutPath V x | Nontrivial (Star p.target)}.Finite,
       Finite (MaximalOutPath V x)] := by
  tfae_have 1 → 2 := finite_star_and_branching_of_isNoetherianPoset
  tfae_have 2 → 3 := fun ⟨h₁, h₂⟩ ↦ finite_maximalOutPath_of_finite_star_and_branching h₁ h₂
  tfae_have 3 → 1 := isNoetherianPoset_of_finite_maximalOutPath
  tfae_finish

/-- `OutPath V x` is a Noetherian poset iff every reachable outgoing star is finite and only
finitely many outgoing paths from `x` terminate at vertices of out-degree `≥ 2`. -/
theorem isNoetherianPoset_outPath_iff_finite_star_and_branching {x : V} :
    Order.IsNoetherianPoset (OutPath V x) ↔
      (∀ p : OutPath V x, Finite (Star p.target)) ∧
        {p : OutPath V x | Nontrivial (Star p.target)}.Finite :=
  ⟨finite_star_and_branching_of_isNoetherianPoset, fun ⟨h₁, h₂⟩ ↦
    isNoetherianPoset_of_finite_maximalOutPath
      (finite_maximalOutPath_of_finite_star_and_branching h₁ h₂)⟩

/-- `OutPath V x` is a Noetherian poset iff `MaximalOutPath V x` is finite. -/
theorem isNoetherianPoset_outPath_iff_finite_maximalOutPath {x : V} :
    Order.IsNoetherianPoset (OutPath V x) ↔ Finite (MaximalOutPath V x) :=
  ⟨fun h ↦ let ⟨h₁, h₂⟩ := finite_star_and_branching_of_isNoetherianPoset h
    finite_maximalOutPath_of_finite_star_and_branching h₁ h₂,
    isNoetherianPoset_of_finite_maximalOutPath⟩

/-- The star-finiteness and finite-branching condition at `x` holds iff `MaximalOutPath V x` is
finite. -/
theorem finite_star_and_branching_iff_finite_maximalOutPath {x : V} :
    ((∀ p : OutPath V x, Finite (Star p.target)) ∧
      {p : OutPath V x | Nontrivial (Star p.target)}.Finite) ↔
      Finite (MaximalOutPath V x) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ finite_maximalOutPath_of_finite_star_and_branching h₁ h₂, fun h ↦
    finite_star_and_branching_of_isNoetherianPoset (isNoetherianPoset_of_finite_maximalOutPath h)⟩

/-- `V` is left Noetherian iff `MaximalOutPath V x` is finite for every vertex `x : V`. -/
theorem isLeftNoetherian_iff_forall_finite_maximalOutPath :
    IsLeftNoetherian V ↔ ∀ x : V, Finite (MaximalOutPath V x) :=
  forall_congr' fun _ ↦ isNoetherianPoset_outPath_iff_finite_maximalOutPath

/-- `Nat.card` formulation of the Noetherian degree-finiteness criterion at `x : V`: `OutPath V x`
is Noetherian iff every reachable outgoing star is finite and `Nat.card (Star p.target) ≤ 1` for
all but finitely many `p : OutPath V x`. -/
theorem isNoetherianPoset_outPath_iff_natCard_star_eventually_le_one {x : V} :
    Order.IsNoetherianPoset (OutPath V x) ↔
      (∀ p : OutPath V x, Finite (Star p.target)) ∧
        {p : OutPath V x | ¬ Nat.card (Star p.target) ≤ 1}.Finite := by
  rw [isNoetherianPoset_outPath_iff_finite_star_and_branching]
  refine and_congr_right fun hstar ↦ ?_
  have hset : {p : OutPath V x | Nontrivial (Star p.target)} =
      {p : OutPath V x | ¬ Nat.card (Star p.target) ≤ 1} := by
    ext p; let _ := Fintype.ofFinite (Star p.target)
    simp [not_le, Nat.card_eq_fintype_card, Fintype.one_lt_card_iff_nontrivial]
  rw [hset]

/-- **Cycle-reachability out-degree bound**: if `OutPath V x` is Noetherian, `p₀ : Path x y`,
`c : Path y y` has positive length `0 < c.length`, and `q : Path y z`, then `Star z` is a
subsingleton (out-degree at most `1`). -/
theorem subsingleton_star_of_reachable_of_cycle {x y z : V}
    (h : Order.IsNoetherianPoset (OutPath V x)) (p₀ : Path x y) {c : Path y y} (hc : 0 < c.length)
    (q : Path y z) : Subsingleton (Star z) := by
  rw [← not_nontrivial_iff_subsingleton]; intro hnt
  have : Finite {p : OutPath V x // Nontrivial (Star p.target)} :=
    (isNoetherianPoset_outPath_iff_finite_star_and_branching.mp h).2.to_subtype
  let f : ℕ → {p : OutPath V x // Nontrivial (Star p.target)} :=
    fun m ↦ ⟨⟨z, p₀.comp ((c.loopPow m).comp q)⟩, hnt⟩
  have hfinj : Function.Injective f := fun m₁ m₂ hm ↦ by
    have hlen := congrArg (fun u : {p : OutPath V x // Nontrivial (Star p.target)} ↦
      u.val.path.length) hm
    simp only [f, Path.length_comp, Path.length_loopPow] at hlen
    exact Nat.mul_right_cancel hc (by omega)
  have : Finite ℕ := Finite.of_injective f hfinj
  exact not_finite ℕ

end MaximalPathEquivalence

/-- A vertex `y : V` *lies on an oriented cycle* if there exists a closed path `c : Path y y` of
positive length `0 < c.length`. -/
def LiesOnOrientedCycle {V : Type u} [Quiver.{v} V] (y : V) : Prop :=
  ∃ c : Path y y, 0 < c.length

lemma liesOnOrientedCycle_def {V : Type u} [Quiver.{v} V] (y : V) :
    LiesOnOrientedCycle y = ∃ c : Path y y, 0 < c.length := rfl

@[simp, grind =] theorem liesOnOrientedCycle_iff {V : Type u} [Quiver.{v} V] {y : V} :
    LiesOnOrientedCycle y ↔ ∃ c : Path y y, 0 < c.length := Iff.rfl

/-- Every vertex-simple cycle witnesses `LiesOnOrientedCycle` at its base vertex. -/
theorem Path.IsCycle.liesOnOrientedCycle {V : Type u} [Quiver.{v} V] {y : V} {c : Path y y}
    (hc : c.IsCycle) : LiesOnOrientedCycle y := ⟨c, hc.length_pos⟩

/-- `HasCycle V` holds iff at least one vertex of `V` lies on an oriented cycle. -/
theorem hasCycle_iff_exists_liesOnOrientedCycle {V : Type u} [Quiver.{v} V] :
    HasCycle V ↔ ∃ y : V, LiesOnOrientedCycle y := by
  rw [hasCycle_iff_exists_length_pos]; rfl

/-- Cyclic rotation: if `p : Path y z` and `q : Path z y` satisfy `0 < (p.comp q).length`, then `z`
also lies on an oriented cycle. -/
theorem LiesOnOrientedCycle.of_comp {V : Type u} [Quiver.{v} V] {y z : V} {p : Path y z}
    {q : Path z y} (h : 0 < (p.comp q).length) : LiesOnOrientedCycle z :=
  ⟨q.comp p, by rw [Path.length_comp] at h ⊢; omega⟩

/-- Every `Prefunctor` preserves `LiesOnOrientedCycle`. -/
theorem _root_.Prefunctor.liesOnOrientedCycle {V : Type u₁} [Quiver.{v₁} V] {W : Type u₂}
    [Quiver.{v₂} W] (F : V ⥤q W) {y : V} (hy : LiesOnOrientedCycle y) :
    LiesOnOrientedCycle (F.obj y) :=
  let ⟨c, hc⟩ := hy; ⟨F.mapPath c, by simpa using hc⟩

end Quiver
