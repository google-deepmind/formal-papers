module

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Perfect 1-Factorizations, Factorization Isomorphisms, and Automorphisms

This module develops perfect $1$-factorizations of simple graphs, Kotzig's conjecture,
alternating-orbit and connectivity characterizations of Hamiltonicity for unions of two
$1$-factors, isomorphisms and automorphism groups of factorizations, fixed-point bounds for
automorphisms of complete-graph $1$-factorizations, and a Frobenius-type unique regular subgroup
counting lemma.

## Main declarations

- `PaperLib.SimpleGraph.IsPerfectOneFactorization` and
  `PaperLib.SimpleGraph.KotzigPerfectOneFactorizationConjecture`: perfect $1$-factorizations and
  Kotzig's open conjecture ($K_{2t}$ admits a perfect $1$-factorization for all $t \ge 2$).
- `PaperLib.SimpleGraph.IsOneFactor.nonempty_iso_cycleGraph_sup_of_iterate_ne`,
  `PaperLib.SimpleGraph.IsOneFactor.isHamiltonian_sup_of_iterate_ne`,
  `PaperLib.SimpleGraph.IsOneFactor.isHamiltonian_sup_iff_iterate_ne`,
  `PaperLib.SimpleGraph.IsOneFactor.isHamiltonian_sup_iff_connected`,
  `PaperLib.SimpleGraph.IsOneFactor.isHamiltonian_sup_iff_nonempty_iso_cycleGraph`, and
  `PaperLib.SimpleGraph.IsKFactorization.isPerfectOneFactorization_iff_connected`:
  alternating-orbit and connectivity criteria for Hamiltonicity of two-factor unions.
- `PaperLib.SimpleGraph.FactorizationIso`,
  `PaperLib.SimpleGraph.AreIsomorphicFactorizations`, and
  `PaperLib.SimpleGraph.factorizationAutGroup`: factorization isomorphisms, range
  characterizations, and automorphism groups with conjugation invariance.
- `PaperLib.SimpleGraph.eq_one_of_three_fixed_points_of_sup_three_connected`,
  `PaperLib.SimpleGraph.ncard_fixedPoints_le_two_of_ne_one`,
  `PaperLib.SimpleGraph.IsPerfectOneFactorization.eq_one_of_three_fixed_points`, and
  `PaperLib.SimpleGraph.IsPerfectOneFactorization.ncard_fixedPoints_le_two`: two-fixed-point
  bound for nontrivial automorphisms of complete-graph $1$-factorizations.
- `PaperLib.MulAction.eq_of_regular_of_fixedPoints_le_one`: uniqueness of a regular subgroup
  inside a finite permutation group whose non-identity elements each fix at most one point.
- `[Nontrivial]` witnesses:
  `PaperLib.SimpleGraph.isPerfectOneFactorization_roundRobinFactor_one`,
  `PaperLib.SimpleGraph.exists_isPerfectOneFactorization_top_fin_four`,
  `PaperLib.SimpleGraph.not_isPerfectOneFactorization_roundRobinFactor_four`,
  `PaperLib.SimpleGraph.not_areIsomorphicFactorizations_bot_roundRobinFactor_one`, and
  `PaperLib.SimpleGraph.not_areIsomorphicFactorizations_roundRobinFactor_one_four`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

private lemma isHamiltonian_congr {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : G.IsHamiltonian) (e : G ≃g G') : G'.IsHamiltonian := fun hW ↦ by
  obtain ⟨a, p, hp⟩ := hG (by rwa [Fintype.card_congr e.toEquiv])
  exact ⟨e a, p.map e.toHom, hp.map e.bijective⟩

private lemma map_adj_equiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) (u v : V) :
    (G.map e.toEmbedding).Adj (e u) (e v) ↔ G.Adj u v :=
  map_adj_apply (f := e.toEmbedding) (G := G) (a := u) (b := v)

private lemma map_sup_equiv {V W : Type*} (G₁ G₂ : SimpleGraph V) (e : V ≃ W) :
    (G₁ ⊔ G₂).map e.toEmbedding = G₁.map e.toEmbedding ⊔ G₂.map e.toEmbedding := by
  ext w₁ w₂; obtain ⟨v₁, rfl⟩ := e.surjective w₁; obtain ⟨v₂, rfl⟩ := e.surjective w₂
  rw [SimpleGraph.sup_adj, map_adj_equiv, map_adj_equiv, map_adj_equiv, SimpleGraph.sup_adj]

private lemma connected_mono {V : Type*} {G H : SimpleGraph V}
    (hG : G.Connected) (hle : G ≤ H) : H.Connected :=
  { preconnected := fun u v ↦ (hG.preconnected u v).mono hle, nonempty := hG.nonempty }

private lemma map_trans_equiv {V₁ V₂ V₃ : Type*} (G : SimpleGraph V₁)
    (e₁ : V₁ ≃ V₂) (e₂ : V₂ ≃ V₃) :
    G.map (e₁.trans e₂).toEmbedding = (G.map e₁.toEmbedding).map e₂.toEmbedding := by
  ext x y; obtain ⟨a, rfl⟩ := (e₁.trans e₂).surjective x
  obtain ⟨b, rfl⟩ := (e₁.trans e₂).surjective y
  exact (map_adj_equiv G (e₁.trans e₂) a b).trans
    ((map_adj_equiv _ e₂ (e₁ a) (e₁ b)).trans (map_adj_equiv G e₁ a b)).symm

section PerfectOneFactorization

variable {V W : Type*}

/-- A family `H : ι → SimpleGraph V` is a **perfect `1`-factorization** of `G` if `H` is a
`1`-factorization of `G` and the union `H i ⊔ H j` of every pair of distinct factors is
Hamiltonian. -/
def IsPerfectOneFactorization [Fintype V] [DecidableEq V] (G : SimpleGraph V) {ι : Type*}
    (H : ι → SimpleGraph V) : Prop :=
  G.IsKFactorization 1 H ∧ ∀ ⦃i j : ι⦄, i ≠ j → (H i ⊔ H j).IsHamiltonian

section
variable [Fintype V] [DecidableEq V]

/-- Definitional expansion of `PaperLib.SimpleGraph.IsPerfectOneFactorization`. -/
theorem isPerfectOneFactorization_def (G : SimpleGraph V) {ι : Type*} (H : ι → SimpleGraph V) :
    IsPerfectOneFactorization G H =
      (G.IsKFactorization 1 H ∧ ∀ ⦃i j : ι⦄, i ≠ j → (H i ⊔ H j).IsHamiltonian) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsPerfectOneFactorization`. -/
@[grind =] theorem isPerfectOneFactorization_iff {G : SimpleGraph V} {ι : Type*}
    {H : ι → SimpleGraph V} :
    IsPerfectOneFactorization G H ↔
      G.IsKFactorization 1 H ∧ ∀ ⦃i j : ι⦄, i ≠ j → (H i ⊔ H j).IsHamiltonian := by
  exact Iff.rfl

/-- Every perfect `1`-factorization is a `1`-factorization. -/
theorem IsPerfectOneFactorization.isKFactorization {G : SimpleGraph V} {ι : Type*}
    {H : ι → SimpleGraph V} (hH : IsPerfectOneFactorization G H) : G.IsKFactorization 1 H := hH.1

/-- In a perfect `1`-factorization, the union of any two distinct factors is Hamiltonian. -/
theorem IsPerfectOneFactorization.isHamiltonian_sup {G : SimpleGraph V} {ι : Type*}
    {H : ι → SimpleGraph V} (hH : IsPerfectOneFactorization G H) {i j : ι} (hij : i ≠ j) :
    (H i ⊔ H j).IsHamiltonian := hH.2 hij

/-- Reindexing a perfect `1`-factorization along an equivalence of index types. -/
theorem IsPerfectOneFactorization.comp_equiv {G : SimpleGraph V} {ι ι' : Type*}
    {H : ι → SimpleGraph V} (hH : IsPerfectOneFactorization G H) (e : ι' ≃ ι) :
    IsPerfectOneFactorization G (H ∘ e) :=
  ⟨hH.isKFactorization.comp_equiv e, fun _ _ hij ↦ hH.isHamiltonian_sup (e.injective.ne hij)⟩

/-- Transporting a perfect `1`-factorization along a graph isomorphism `e : G ≃g G'`. -/
theorem IsPerfectOneFactorization.congr [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W} {ι : Type*} {H : ι → SimpleGraph V}
    (hH : IsPerfectOneFactorization G H) (e : G ≃g G') :
    IsPerfectOneFactorization G' (fun i ↦ (H i).map e.toEquiv.toEmbedding) := by
  refine ⟨hH.isKFactorization.congr e, fun i j hij ↦ ?_⟩
  rw [← map_sup_equiv]
  exact isHamiltonian_congr (hH.isHamiltonian_sup hij)
    ⟨e.toEquiv, fun {u v} ↦ map_adj_equiv (H i ⊔ H j) e.toEquiv u v⟩

end

/-- **Kotzig's perfect `1`-factorization conjecture**: for every integer `t ≥ 2`, the complete
graph on `2 * t` vertices admits a perfect `1`-factorization. -/
def KotzigPerfectOneFactorizationConjecture : Prop :=
  ∀ t : ℕ, 2 ≤ t → ∃ H : Fin (2 * t - 1) → SimpleGraph (Fin (2 * t)),
    IsPerfectOneFactorization (⊤ : SimpleGraph (Fin (2 * t))) H

/-- Definitional expansion of `PaperLib.SimpleGraph.KotzigPerfectOneFactorizationConjecture`. -/
theorem kotzigPerfectOneFactorizationConjecture_def :
    KotzigPerfectOneFactorizationConjecture =
      (∀ t : ℕ, 2 ≤ t → ∃ H : Fin (2 * t - 1) → SimpleGraph (Fin (2 * t)),
        IsPerfectOneFactorization (⊤ : SimpleGraph (Fin (2 * t))) H) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.KotzigPerfectOneFactorizationConjecture`. -/
@[grind =] theorem kotzigPerfectOneFactorizationConjecture_iff :
    KotzigPerfectOneFactorizationConjecture ↔
      ∀ t : ℕ, 2 ≤ t → ∃ H : Fin (2 * t - 1) → SimpleGraph (Fin (2 * t)),
        IsPerfectOneFactorization (⊤ : SimpleGraph (Fin (2 * t))) H := by
  exact Iff.rfl

end PerfectOneFactorization

section AlternatingOrbit

variable {V : Type*}

private lemma comp_involutive_injective {G : SimpleGraph V} {μ₁ μ₂ : V → V}
    (hμ₁ : G.IsOneFactor μ₁) (hμ₂ : G.IsOneFactor μ₂) : Function.Injective (μ₂ ∘ μ₁) :=
  hμ₂.involutive.injective.comp hμ₁.involutive.injective

private lemma iterate_comp_mul_apply_oneFactor {G : SimpleGraph V} {μ₁ μ₂ : V → V}
    (hμ₁ : G.IsOneFactor μ₁) (hμ₂ : G.IsOneFactor μ₂) (a : ℕ) (v : V) :
    (μ₂ ∘ μ₁)^[a] (μ₁ ((μ₂ ∘ μ₁)^[a] v)) = μ₁ v := by
  induction a generalizing v with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih]
    simp only [Function.comp_apply, hμ₁.apply_apply, hμ₂.apply_apply]

private lemma oneFactor_apply_iterate_ne_iterate {G : SimpleGraph V} {μ₁ μ₂ : V → V}
    (hμ₁ : G.IsOneFactor μ₁) (hμ₂ : G.IsOneFactor μ₂) (v₀ : V) (a b : ℕ) :
    μ₁ ((μ₂ ∘ μ₁)^[a] v₀) ≠ (μ₂ ∘ μ₁)^[b] v₀ := by
  intro heq
  have hsum : μ₁ v₀ = (μ₂ ∘ μ₁)^[a + b] v₀ := by
    calc
      μ₁ v₀ = (μ₂ ∘ μ₁)^[a] (μ₁ ((μ₂ ∘ μ₁)^[a] v₀)) :=
        (iterate_comp_mul_apply_oneFactor hμ₁ hμ₂ a v₀).symm
      _ = (μ₂ ∘ μ₁)^[a + b] v₀ := by rw [heq, ← Function.iterate_add_apply]
  have hinj := (comp_involutive_injective hμ₁ hμ₂).iterate
  rcases Nat.even_or_odd (a + b) with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [show a + b = s + s by omega, Function.iterate_add_apply] at hsum
    exact hμ₁.ne ((μ₂ ∘ μ₁)^[s] v₀) (hinj s (by
      rw [iterate_comp_mul_apply_oneFactor hμ₁ hμ₂ s v₀, hsum]))
  · rw [show a + b = s + (s + 1) by omega, Function.iterate_add_apply,
      Function.iterate_succ_apply'] at hsum
    exact hμ₂.ne (μ₁ ((μ₂ ∘ μ₁)^[s] v₀)) (hinj s (by
      rw [iterate_comp_mul_apply_oneFactor hμ₁ hμ₂ s v₀, hsum]; rfl)).symm

private lemma iterate_inj_lt {G : SimpleGraph V} {μ₁ μ₂ : V → V} {m : ℕ}
    (hμ₁ : G.IsOneFactor μ₁) (hμ₂ : G.IsOneFactor μ₂) {v₀ : V}
    (horb : ∀ k : ℕ, 0 < k → k < m → (μ₂ ∘ μ₁)^[k] v₀ ≠ v₀)
    {a b : ℕ} (ha : a < m) (hb : b < m) (hab : (μ₂ ∘ μ₁)^[a] v₀ = (μ₂ ∘ μ₁)^[b] v₀) :
    a = b := by
  have hf_inj := comp_involutive_injective hμ₁ hμ₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (μ₂ ∘ μ₁)^[a] v₀ = (μ₂ ∘ μ₁)^[a] ((μ₂ ∘ μ₁)^[b - a] v₀) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hab
    exact horb (b - a) (by omega) (by omega) (hf_inj.iterate a h1).symm
  · have h1 : (μ₂ ∘ μ₁)^[b] v₀ = (μ₂ ∘ μ₁)^[b] ((μ₂ ∘ μ₁)^[a - b] v₀) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le]; exact hab.symm
    exact horb (a - b) (by omega) (by omega) (hf_inj.iterate b h1).symm

private lemma iterate_period_of_iterate_ne [Fintype V] {G : SimpleGraph V} {μ₁ μ₂ : V → V}
    {m : ℕ} (hμ₁ : G.IsOneFactor μ₁) (hμ₂ : G.IsOneFactor μ₂)
    (hcard : Fintype.card V = 2 * m) (v₀ : V)
    (horb : ∀ k : ℕ, 0 < k → k < m → (μ₂ ∘ μ₁)^[k] v₀ ≠ v₀) :
    (μ₂ ∘ μ₁)^[m] v₀ = v₀ := by
  classical
  let f := μ₂ ∘ μ₁
  have hfin_inj : Function.Injective (fun k : Fin m ↦ f^[k.val] v₀) :=
    fun a b hab ↦ Fin.ext (iterate_inj_lt hμ₁ hμ₂ horb a.isLt b.isLt hab)
  have hfin_inj₁ : Function.Injective (fun k : Fin m ↦ μ₁ (f^[k.val] v₀)) :=
    hμ₁.involutive.injective.comp hfin_inj
  let O₀ : Finset V := Finset.univ.image (fun k : Fin m ↦ f^[k.val] v₀)
  let O₁ : Finset V := Finset.univ.image (fun k : Fin m ↦ μ₁ (f^[k.val] v₀))
  have hdisjO : Disjoint O₀ O₁ := Finset.disjoint_left.mpr fun _ hv₀ hv₁ ↦ by
    rcases Finset.mem_image.mp hv₀ with ⟨a, -, rfl⟩
    rcases Finset.mem_image.mp hv₁ with ⟨b, -, hb⟩
    exact oneFactor_apply_iterate_ne_iterate hμ₁ hμ₂ v₀ b.val a.val hb
  have hunion : O₀ ∪ O₁ = Finset.univ := Finset.eq_univ_of_card _ <| by
    rw [Finset.card_union_of_disjoint hdisjO, Finset.card_image_of_injective _ hfin_inj,
      Finset.card_image_of_injective _ hfin_inj₁, Finset.card_fin, hcard]
    omega
  rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ (f^[m] v₀)) with h0 | h1
  · rcases Finset.mem_image.mp h0 with ⟨k, -, hk⟩
    have h2 : f^[k.val] v₀ = f^[k.val] (f^[m - k.val] v₀) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' k.isLt.le]; exact hk
    have h3 : f^[m - k.val] v₀ = v₀ := ((comp_involutive_injective hμ₁ hμ₂).iterate k.val h2).symm
    by_cases hk0 : k.val = 0
    · simpa [hk0] using h3
    · exact absurd h3 (horb (m - k.val) (by omega) (by omega))
  · rcases Finset.mem_image.mp h1 with ⟨k, -, hk⟩
    exact absurd hk (oneFactor_apply_iterate_ne_iterate hμ₁ hμ₂ v₀ k.val m)

/-- If two `1`-factors `μ₁` and `μ₂` on a finite graph of even order `2 * m` (`2 ≤ m`) satisfy
`(μ₂ ∘ μ₁)^[k] v₀ ≠ v₀` for all `0 < k < m`, then the union
`hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph` is isomorphic to `cycleGraph (Fintype.card V)`. -/
theorem IsOneFactor.nonempty_iso_cycleGraph_sup_of_iterate_ne [Fintype V] {G : SimpleGraph V}
    {μ₁ μ₂ : V → V} {m : ℕ} (hμ₁ : G.IsOneFactor μ₁) (hμ₂ : G.IsOneFactor μ₂)
    (hcard : Fintype.card V = 2 * m) (hm : 2 ≤ m)
    (v₀ : V) (horb : ∀ k : ℕ, 0 < k → k < m → (μ₂ ∘ μ₁)^[k] v₀ ≠ v₀) :
    Nonempty ((hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph) ≃g cycleGraph (Fintype.card V)) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  let f := μ₂ ∘ μ₁
  have hper : f^[m] v₀ = v₀ := iterate_period_of_iterate_ne hμ₁ hμ₂ hcard v₀ horb
  let φ : Fin (2 * m) → V := fun i ↦
    if i.val % 2 = 0 then f^[i.val / 2] v₀ else μ₁ (f^[i.val / 2] v₀)
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
      simp only [φ, hi, hj, ↓reduceIte] at hij
    · have := iterate_inj_lt hμ₁ hμ₂ horb (by omega : i.val / 2 < m) (by omega) hij
      exact Fin.ext (by omega)
    · exact absurd hij.symm (oneFactor_apply_iterate_ne_iterate hμ₁ hμ₂ v₀ (j.val / 2) (i.val / 2))
    · exact absurd hij (oneFactor_apply_iterate_ne_iterate hμ₁ hμ₂ v₀ (i.val / 2) (j.val / 2))
    · have := iterate_inj_lt hμ₁ hμ₂ horb (by omega : i.val / 2 < m) (by omega)
        (hμ₁.involutive.injective hij)
      exact Fin.ext (by omega)
  let e : Fin (2 * m) ≃ V := Equiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [Fintype.card_fin, hcard]⟩)
  have hne_one : (1 : Fin (2 * m)).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega : 1 < 2 * m)
  have hμ_step : ∀ i : Fin (2 * m),
      (μ₁ (φ i) = φ (i + 1) ∧ μ₂ (φ i) = φ (i - 1)) ∨
        (μ₁ (φ i) = φ (i - 1) ∧ μ₂ (φ i) = φ (i + 1)) := by
    intro i
    have hadd_val : (i + 1 : Fin (2 * m)).val = (i.val + 1) % (2 * m) := by
        rw [Fin.val_add, hne_one]
    have hsub_val : (i - 1 : Fin (2 * m)).val = (2 * m - 1 + i.val) % (2 * m) := by
      rw [Fin.val_sub, hne_one]
    have hsub_pos (hi0 : i.val ≠ 0) : (i - 1 : Fin (2 * m)).val = i.val - 1 := by
      rw [hsub_val, show 2 * m - 1 + i.val = 2 * m + (i.val - 1) by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    by_cases hi : i.val % 2 = 0
    · refine Or.inl ⟨?_, ?_⟩
      · have hadd : (i + 1 : Fin (2 * m)).val = i.val + 1 :=
          hadd_val.trans (Nat.mod_eq_of_lt (by omega))
        simp only [φ, hi, show (i + 1 : Fin (2 * m)).val % 2 ≠ 0 by omega,
          show (i + 1 : Fin (2 * m)).val / 2 = i.val / 2 by omega, ↓reduceIte]
      · by_cases hi0 : i.val = 0
        · have hsub : (i - 1 : Fin (2 * m)).val = 2 * m - 1 := by
            rw [hsub_val, hi0, add_zero]; exact Nat.mod_eq_of_lt (by omega)
          simp only [φ, hi0, show (i - 1 : Fin (2 * m)).val % 2 ≠ 0 by omega,
            show (i - 1 : Fin (2 * m)).val / 2 = m - 1 by omega, ↓reduceIte, Nat.zero_div,
            Function.iterate_zero_apply]
          calc
            μ₂ v₀ = μ₂ (f^[m] v₀) := by rw [hper]
            _ = μ₂ (f (f^[m - 1] v₀)) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, Function.iterate_succ_apply']
            _ = μ₁ (f^[m - 1] v₀) := hμ₂.apply_apply _
        · have hsub := hsub_pos hi0
          simp only [φ, hi, show (i - 1 : Fin (2 * m)).val % 2 ≠ 0 by omega, ↓reduceIte]
          rw [show i.val / 2 =
              (i - 1 : Fin (2 * m)).val / 2 + 1 by omega, Function.iterate_succ_apply']
          exact hμ₂.apply_apply _
    · refine Or.inr ⟨?_, ?_⟩
      · have hsub := hsub_pos (by omega)
        simp only [φ, hi, show (i - 1 : Fin (2 * m)).val % 2 = 0 by omega,
          show (i - 1 : Fin (2 * m)).val / 2 = i.val / 2 by omega, ↓reduceIte, hμ₁.apply_apply]
      · by_cases hilast : i.val = 2 * m - 1
        · have hadd : (i + 1 : Fin (2 * m)).val = 0 := by
            rw [hadd_val, hilast, show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self]
          simp only [φ, hi, show (i + 1 : Fin (2 * m)).val % 2 = 0 by omega,
            show (i + 1 : Fin (2 * m)).val / 2 =
                0 by omega, ↓reduceIte, Function.iterate_zero_apply]
          change f (f^[i.val / 2] v₀) = v₀
          rw [← Function.iterate_succ_apply' f (i.val / 2) v₀,
            show (i.val / 2).succ = m by omega, hper]
        · have hadd : (i + 1 : Fin (2 * m)).val = i.val + 1 :=
            hadd_val.trans (Nat.mod_eq_of_lt (by omega))
          simp only [φ, hi, show (i + 1 : Fin (2 * m)).val % 2 = 0 by omega,
            show (i + 1 : Fin (2 * m)).val / 2 = i.val / 2 + 1 by omega, ↓reduceIte]
          exact (Function.iterate_succ_apply' f (i.val / 2) v₀).symm
  have hadj : ∀ i j : Fin (2 * m),
      (hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph).Adj (e i) (e j) ↔ (cycleGraph (2 * m)).Adj i j := by
    intro i j
    have hsup : (hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph).Adj (φ i) (φ j) ↔
        μ₁ (φ i) = φ j ∨ μ₂ (φ i) = φ j := by simp [SimpleGraph.sup_adj]
    have hcyc : (cycleGraph (2 * m)).Adj i j ↔ i - j = 1 ∨ j - i = 1 := by
      rw [cycleGraph_adj', Fin.ext_iff, Fin.ext_iff, hne_one]
    have hstep_iff : μ₁ (φ i) = φ j ∨ μ₂ (φ i) = φ j ↔ i + 1 = j ∨ i - 1 = j := by
      rcases hμ_step i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hφ_inj.eq_iff, hφ_inj.eq_iff]
      · rw [h1, h2, hφ_inj.eq_iff, hφ_inj.eq_iff, or_comm]
    have harith : (i + 1 = j ∨ i - 1 = j) ↔ (i - j = 1 ∨ j - i = 1) := by
      rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, sub_eq_iff_eq_add,
        add_comm 1 j, add_comm 1 i, eq_comm (a := j), or_comm]
    exact hsup.trans (hstep_iff.trans (harith.trans hcyc.symm))
  rw [hcard]
  exact ⟨(⟨e, fun {i j} ↦ hadj i j⟩ : cycleGraph (2 * m) ≃g _).symm⟩

/-- Alternating-orbit criterion for Hamiltonicity of the union of two `1`-factors on a finite
vertex type of order `2 * m` (`2 ≤ m`). -/
theorem IsOneFactor.isHamiltonian_sup_of_iterate_ne [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {μ₁ μ₂ : V → V} {m : ℕ}
    (hμ₁ : G.IsOneFactor μ₁) (hμ₂ : G.IsOneFactor μ₂)
    (hcard : Fintype.card V = 2 * m) (hm : 2 ≤ m)
    (v₀ : V) (horb : ∀ k : ℕ, 0 < k → k < m → (μ₂ ∘ μ₁)^[k] v₀ ≠ v₀) :
    (hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph).IsHamiltonian := by
  obtain ⟨e⟩ := IsOneFactor.nonempty_iso_cycleGraph_sup_of_iterate_ne hμ₁ hμ₂ hcard hm v₀ horb
  exact isHamiltonian_congr (isHamiltonian_cycleGraph (by omega)) e.symm

private lemma iterate_ne_of_connected_sup [Fintype V] {G : SimpleGraph V} {μ₁ μ₂ : V → V}
    {m : ℕ} (hμ₁ : G.IsOneFactor μ₁) (hμ₂ : G.IsOneFactor μ₂)
    (hcard : Fintype.card V = 2 * m)
    (hconn : (hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph).Connected) (v₀ : V) :
    ∀ k : ℕ, 0 < k → k < m → (μ₂ ∘ μ₁)^[k] v₀ ≠ v₀ := by
  classical
  intro k hkpos hkm hper
  let f := μ₂ ∘ μ₁
  let S : Finset V :=
    Finset.univ.image (fun j : Fin k ↦ f^[j.val] v₀) ∪
      Finset.univ.image (fun j : Fin k ↦ μ₁ (f^[j.val] v₀))
  have hmem_f : ∀ j : ℕ, j < k → f^[j] v₀ ∈ S := fun j hj ↦
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
  have hmem_μ₁f : ∀ j : ℕ, j < k → μ₁ (f^[j] v₀) ∈ S := fun j hj ↦
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
  have hS_closed : ∀ u w : V,
      (hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph).Adj u w → u ∈ S → w ∈ S := by
    intro u w huw hu
    rw [SimpleGraph.sup_adj, hμ₁.toSimpleGraph_adj, hμ₂.toSimpleGraph_adj] at huw
    rcases Finset.mem_union.mp hu with h0 | h1
    · rcases Finset.mem_image.mp h0 with ⟨⟨j, hj⟩, -, rfl⟩
      rcases huw with rfl | rfl
      · exact hmem_μ₁f j hj
      · rcases j with _ | r
        · have heq : μ₂ (f^[0] v₀) = μ₁ (f^[k - 1] v₀) := by
            calc
              μ₂ (f^[0] v₀) = μ₂ (f^[k] v₀) := by rw [Function.iterate_zero_apply, hper]
              _ = μ₂ (f (f^[k - 1] v₀)) := by
                conv_lhs => rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply']
              _ = μ₁ (f^[k - 1] v₀) := hμ₂.apply_apply _
          exact heq ▸ hmem_μ₁f (k - 1) (by omega)
        · exact (by rw [Function.iterate_succ_apply']; exact hμ₂.apply_apply _ :
            μ₂ (f^[r + 1] v₀) = μ₁ (f^[r] v₀)) ▸ hmem_μ₁f r (by omega)
    · rcases Finset.mem_image.mp h1 with ⟨⟨j, hj⟩, -, rfl⟩
      rcases huw with rfl | rfl
      · rw [hμ₁.apply_apply]; exact hmem_f j hj
      · rw [show μ₂ (μ₁ (f^[j] v₀)) = f^[j + 1] v₀ from (Function.iterate_succ_apply' f j v₀).symm]
        by_cases hj' : j + 1 < k
        · exact hmem_f (j + 1) hj'
        · rw [show j + 1 = k by omega, hper]; exact hmem_f 0 hkpos
  have hreach : ∀ {u w : V},
      (hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph).Reachable u w → u ∈ S → w ∈ S := by
    intro u w ⟨p⟩
    induction p with
    | nil => exact id
    | @cons a b c hab _ ih => exact fun ha ↦ ih (hS_closed a b hab ha)
  have huniv : S = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun w ↦ hreach (hconn.preconnected v₀ w) (hmem_f 0 hkpos)
  have hle : S.card ≤ 2 * k :=
    (Finset.card_union_le _ _).trans <|
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by simp; omega)
  rw [huniv, Finset.card_univ, hcard] at hle
  omega

/-- Complete alternating-orbit characterization of Hamiltonicity for the union of two `1`-factors
on a finite vertex type of order `2 * m` (`2 ≤ m`). -/
theorem IsOneFactor.isHamiltonian_sup_iff_iterate_ne [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {μ₁ μ₂ : V → V} {m : ℕ}
    (hμ₁ : G.IsOneFactor μ₁) (hμ₂ : G.IsOneFactor μ₂)
    (hcard : Fintype.card V = 2 * m) (hm : 2 ≤ m) (v₀ : V) :
    (hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph).IsHamiltonian ↔
      ∀ k : ℕ, 0 < k → k < m → (μ₂ ∘ μ₁)^[k] v₀ ≠ v₀ :=
  ⟨fun h ↦ iterate_ne_of_connected_sup hμ₁ hμ₂ hcard h.connected v₀,
    IsOneFactor.isHamiltonian_sup_of_iterate_ne hμ₁ hμ₂ hcard hm v₀⟩

/-- For two `1`-factors on a finite vertex type with at least `3` vertices, their union is
Hamiltonian if and only if it is connected. -/
theorem IsOneFactor.isHamiltonian_sup_iff_connected [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {μ₁ μ₂ : V → V}
    (hμ₁ : G.IsOneFactor μ₁) (hμ₂ : G.IsOneFactor μ₂) (hcard : 3 ≤ Fintype.card V) :
    (hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph).IsHamiltonian ↔
      (hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph).Connected := by
  refine ⟨fun h ↦ h.connected, fun hconn ↦ ?_⟩
  obtain ⟨m, hm_eq⟩ := even_card_of_isOneFactor hμ₁
  have hcard2 : Fintype.card V = 2 * m := by omega
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  exact IsOneFactor.isHamiltonian_sup_of_iterate_ne hμ₁ hμ₂ hcard2 (by omega) v₀
    (iterate_ne_of_connected_sup hμ₁ hμ₂ hcard2 hconn v₀)

/-- For two `1`-factors on a finite vertex type with at least `3` vertices, their union is
Hamiltonian if and only if it is isomorphic to `cycleGraph (Fintype.card V)`. -/
theorem IsOneFactor.isHamiltonian_sup_iff_nonempty_iso_cycleGraph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {μ₁ μ₂ : V → V}
    (hμ₁ : G.IsOneFactor μ₁) (hμ₂ : G.IsOneFactor μ₂) (hcard : 3 ≤ Fintype.card V) :
    (hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph).IsHamiltonian ↔
      Nonempty ((hμ₁.toSimpleGraph ⊔ hμ₂.toSimpleGraph) ≃g cycleGraph (Fintype.card V)) := by
  refine ⟨fun hham ↦ ?_, fun ⟨e⟩ ↦ isHamiltonian_congr (isHamiltonian_cycleGraph hcard) e.symm⟩
  obtain ⟨m, hm_eq⟩ := even_card_of_isOneFactor hμ₁
  have hcard2 : Fintype.card V = 2 * m := by omega
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  exact IsOneFactor.nonempty_iso_cycleGraph_sup_of_iterate_ne hμ₁ hμ₂ hcard2 (by omega) v₀
    (iterate_ne_of_connected_sup hμ₁ hμ₂ hcard2 hham.connected v₀)

/-- On a finite vertex type with at least `3` vertices, a `1`-factorization is perfect if and only
if the union of every pair of distinct factors is connected. -/
theorem IsKFactorization.isPerfectOneFactorization_iff_connected [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ι : Type*} {H : ι → SimpleGraph V}
    (hH : G.IsKFactorization 1 H) (hcard : 3 ≤ Fintype.card V) :
    IsPerfectOneFactorization G H ↔ ∀ ⦃i j : ι⦄, i ≠ j → (H i ⊔ H j).Connected := by
  rw [isPerfectOneFactorization_iff, and_iff_right hH]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  obtain ⟨μ₁, hμ₁, h₁⟩ := isKFactor_one_iff_exists_isOneFactor.mp (hH.isKFactor i)
  obtain ⟨μ₂, hμ₂, h₂⟩ := isKFactor_one_iff_exists_isOneFactor.mp (hH.isKFactor j)
  rw [← h₁, ← h₂]
  exact IsOneFactor.isHamiltonian_sup_iff_connected hμ₁ hμ₂ hcard

end AlternatingOrbit

section FactorizationIso

variable {V V₁ V₂ V₃ V₁' V₂' ι ι₁ ι₂ ι₃ ι₁' ι₂' : Type*}

/-- An isomorphism between two graph families `H₁ : ι₁ → SimpleGraph V₁` and
`H₂ : ι₂ → SimpleGraph V₂`, consisting of a vertex bijection `toEquiv` and a factor-index
bijection `indexEquiv` preserving adjacency in every factor. -/
@[ext]
structure FactorizationIso (H₁ : ι₁ → SimpleGraph V₁) (H₂ : ι₂ → SimpleGraph V₂) where
  /-- The underlying bijection on vertex sets. -/
  toEquiv : V₁ ≃ V₂
  /-- The underlying bijection on factor index sets. -/
  indexEquiv : ι₁ ≃ ι₂
  /-- Compatibility of adjacency between each factor `H₁ i` and `H₂ (indexEquiv i)`. -/
  map_adj_iff :
    ∀ (i : ι₁) (u v : V₁), (H₁ i).Adj u v ↔ (H₂ (indexEquiv i)).Adj (toEquiv u) (toEquiv v)

variable {H₁ : ι₁ → SimpleGraph V₁} {H₂ : ι₂ → SimpleGraph V₂} {H₃ : ι₃ → SimpleGraph V₃}

/-- The identity isomorphism of a graph family `H`. -/
def FactorizationIso.refl (H : ι → SimpleGraph V) : FactorizationIso H H :=
  ⟨Equiv.refl V, Equiv.refl ι, fun _ _ _ ↦ Iff.rfl⟩

/-- The vertex equivalence of `FactorizationIso.refl H` is `Equiv.refl V`. -/
@[simp] theorem FactorizationIso.refl_toEquiv (H : ι → SimpleGraph V) :
    (FactorizationIso.refl H).toEquiv = Equiv.refl V := by rfl

/-- The index equivalence of `FactorizationIso.refl H` is `Equiv.refl ι`. -/
@[simp] theorem FactorizationIso.refl_indexEquiv (H : ι → SimpleGraph V) :
    (FactorizationIso.refl H).indexEquiv = Equiv.refl ι := by rfl

/-- The inverse of a `FactorizationIso`. -/
def FactorizationIso.symm (e : FactorizationIso H₁ H₂) : FactorizationIso H₂ H₁ :=
  ⟨e.toEquiv.symm, e.indexEquiv.symm, fun j u v ↦ by
    simpa using (e.map_adj_iff (e.indexEquiv.symm j) (e.toEquiv.symm u) (e.toEquiv.symm v)).symm⟩

/-- The vertex equivalence of `e.symm` is `e.toEquiv.symm`. -/
@[simp] theorem FactorizationIso.symm_toEquiv (e : FactorizationIso H₁ H₂) :
    e.symm.toEquiv = e.toEquiv.symm := by rfl

/-- The index equivalence of `e.symm` is `e.indexEquiv.symm`. -/
@[simp] theorem FactorizationIso.symm_indexEquiv (e : FactorizationIso H₁ H₂) :
    e.symm.indexEquiv = e.indexEquiv.symm := by rfl

/-- Composition of two `FactorizationIso`s. -/
def FactorizationIso.trans (e₁ : FactorizationIso H₁ H₂) (e₂ : FactorizationIso H₂ H₃) :
    FactorizationIso H₁ H₃ :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, e₁.indexEquiv.trans e₂.indexEquiv, fun i u v ↦
    (e₁.map_adj_iff i u v).trans (e₂.map_adj_iff (e₁.indexEquiv i) (e₁.toEquiv u) (e₁.toEquiv v))⟩

/-- The vertex equivalence of `e₁.trans e₂` is `e₁.toEquiv.trans e₂.toEquiv`. -/
@[simp] theorem FactorizationIso.trans_toEquiv
    (e₁ : FactorizationIso H₁ H₂) (e₂ : FactorizationIso H₂ H₃) :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := by rfl

/-- The index equivalence of `e₁.trans e₂` is `e₁.indexEquiv.trans e₂.indexEquiv`. -/
@[simp] theorem FactorizationIso.trans_indexEquiv
    (e₁ : FactorizationIso H₁ H₂) (e₂ : FactorizationIso H₂ H₃) :
    (e₁.trans e₂).indexEquiv = e₁.indexEquiv.trans e₂.indexEquiv := by rfl

/-- Transporting a graph family `H` along a vertex equivalence `e : V₁ ≃ V₂` produces a canonical
`FactorizationIso`. -/
def FactorizationIso.mapEquiv (H : ι → SimpleGraph V₁) (e : V₁ ≃ V₂) :
    FactorizationIso H (fun i ↦ (H i).map e.toEmbedding) :=
  ⟨e, Equiv.refl ι, fun i u v ↦
    (map_adj_apply (f := e.toEmbedding) (G := H i) (a := u) (b := v)).symm⟩

/-- A `FactorizationIso` maps each factor `H₁ i` onto `H₂ (e.indexEquiv i)`. -/
theorem FactorizationIso.map_factor_eq (e : FactorizationIso H₁ H₂) (i : ι₁) :
    (H₁ i).map e.toEquiv.toEmbedding = H₂ (e.indexEquiv i) := by
  ext w₁ w₂
  obtain ⟨u, rfl⟩ := e.toEquiv.surjective w₁; obtain ⟨v, rfl⟩ := e.toEquiv.surjective w₂
  rw [map_adj_equiv]; exact e.map_adj_iff i u v

/-- A `FactorizationIso` between `k`-factorizations of `G₁` and `G₂` induces a graph isomorphism
`G₁ ≃g G₂`. -/
def FactorizationIso.toGraphIso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k : ℕ}
    (e : FactorizationIso H₁ H₂) (hH₁ : G₁.IsKFactorization k H₁) (hH₂ : G₂.IsKFactorization k H₂) :
    G₁ ≃g G₂ where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    rw [← hH₁.iSup_eq, ← hH₂.iSup_eq, iSup_adj, iSup_adj]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨e.indexEquiv.symm j, (e.map_adj_iff _ u v).mpr (by simpa using hj)⟩,
      fun ⟨i, hi⟩ ↦ ⟨e.indexEquiv i, (e.map_adj_iff i u v).mp hi⟩⟩

/-- The underlying vertex equivalence of `e.toGraphIso hH₁ hH₂` is `e.toEquiv`. -/
@[simp] theorem FactorizationIso.toGraphIso_toEquiv {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {k : ℕ} (e : FactorizationIso H₁ H₂)
    (hH₁ : G₁.IsKFactorization k H₁) (hH₂ : G₂.IsKFactorization k H₂) :
    (e.toGraphIso hH₁ hH₂).toEquiv = e.toEquiv := by rfl

/-- Two graph families `H₁` and `H₂` are **isomorphic factorizations** if there exists a
`FactorizationIso H₁ H₂`. -/
def AreIsomorphicFactorizations (H₁ : ι₁ → SimpleGraph V₁) (H₂ : ι₂ → SimpleGraph V₂) : Prop :=
  Nonempty (FactorizationIso H₁ H₂)

/-- Definitional expansion of `PaperLib.SimpleGraph.AreIsomorphicFactorizations`. -/
theorem areIsomorphicFactorizations_def (H₁ : ι₁ → SimpleGraph V₁) (H₂ : ι₂ → SimpleGraph V₂) :
    AreIsomorphicFactorizations H₁ H₂ = Nonempty (FactorizationIso H₁ H₂) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.AreIsomorphicFactorizations`. -/
@[simp, grind =] theorem areIsomorphicFactorizations_iff :
    AreIsomorphicFactorizations H₁ H₂ ↔ Nonempty (FactorizationIso H₁ H₂) := by exact Iff.rfl

/-- Reflexivity of `PaperLib.SimpleGraph.AreIsomorphicFactorizations`. -/
theorem AreIsomorphicFactorizations.refl (H : ι → SimpleGraph V) :
    AreIsomorphicFactorizations H H := ⟨FactorizationIso.refl H⟩

/-- Symmetry of `PaperLib.SimpleGraph.AreIsomorphicFactorizations`. -/
theorem AreIsomorphicFactorizations.symm (h : AreIsomorphicFactorizations H₁ H₂) :
    AreIsomorphicFactorizations H₂ H₁ := h.map FactorizationIso.symm

/-- Transitivity of `PaperLib.SimpleGraph.AreIsomorphicFactorizations`. -/
theorem AreIsomorphicFactorizations.trans (h₁ : AreIsomorphicFactorizations H₁ H₂)
    (h₂ : AreIsomorphicFactorizations H₂ H₃) : AreIsomorphicFactorizations H₁ H₃ := by
  obtain ⟨e₁⟩ := h₁; obtain ⟨e₂⟩ := h₂; exact ⟨e₁.trans e₂⟩

/-- Reindexing the left-hand factorization along an index equivalence preserves isomorphism. -/
theorem AreIsomorphicFactorizations.comp_equiv_left (h : AreIsomorphicFactorizations H₁ H₂)
    (e : ι₁' ≃ ι₁) : AreIsomorphicFactorizations (H₁ ∘ e) H₂ := by
  obtain ⟨iso⟩ := h
  exact ⟨⟨iso.toEquiv, e.trans iso.indexEquiv, fun i u v ↦ iso.map_adj_iff (e i) u v⟩⟩

/-- Reindexing the right-hand factorization along an index equivalence preserves isomorphism. -/
theorem AreIsomorphicFactorizations.comp_equiv_right (h : AreIsomorphicFactorizations H₁ H₂)
    (e : ι₂' ≃ ι₂) : AreIsomorphicFactorizations H₁ (H₂ ∘ e) := (h.symm.comp_equiv_left e).symm

/-- Transporting the left-hand factorization along a vertex equivalence preserves isomorphism. -/
theorem AreIsomorphicFactorizations.congr_left (h : AreIsomorphicFactorizations H₁ H₂)
    (e : V₁ ≃ V₁') : AreIsomorphicFactorizations (fun i ↦ (H₁ i).map e.toEmbedding) H₂ :=
  AreIsomorphicFactorizations.trans ⟨(FactorizationIso.mapEquiv H₁ e).symm⟩ h

/-- Transporting the right-hand factorization along a vertex equivalence preserves isomorphism. -/
theorem AreIsomorphicFactorizations.congr_right (h : AreIsomorphicFactorizations H₁ H₂)
    (e : V₂ ≃ V₂') : AreIsomorphicFactorizations H₁ (fun j ↦ (H₂ j).map e.toEmbedding) :=
  h.trans ⟨FactorizationIso.mapEquiv H₂ e⟩

/-- In a `k`-factorization with `0 < k` on a nonempty vertex type, distinct indices yield
distinct factors. -/
theorem IsKFactorization.injective [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    {H : ι → SimpleGraph V} (hH : G.IsKFactorization k H) (hk : 0 < k) :
    Function.Injective H := by
  intro i j hij
  by_contra hne
  have hdisj : Disjoint (H i) (H j) := hH.pairwise_disjoint hne
  rw [hij, disjoint_self] at hdisj
  obtain ⟨v⟩ := ‹Nonempty V›
  have henc := (hH.isKFactor j).encard_neighborSet v
  rw [hdisj] at henc
  exact hk.ne' (by simpa using henc.symm)

private lemma range_map_factor_eq (e : FactorizationIso H₁ H₂) :
    Set.range (fun i ↦ (H₁ i).map e.toEquiv.toEmbedding) = Set.range H₂ := by
  ext K
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨e.indexEquiv i, (e.map_factor_eq i).symm.trans hi⟩, fun ⟨j, hj⟩ ↦ ?_⟩
  refine ⟨e.indexEquiv.symm j, (e.map_factor_eq (e.indexEquiv.symm j)).trans (by simpa using hj)⟩

/-- On a nonempty vertex type, two `1`-factorizations `H₁` and `H₂` are isomorphic if and only if
some vertex bijection `e : V₁ ≃ V₂` carries `Set.range H₁` onto `Set.range H₂`. -/
theorem areIsomorphicFactorizations_iff_exists_equiv [Nonempty V₁]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hH₁ : G₁.IsKFactorization 1 H₁) (hH₂ : G₂.IsKFactorization 1 H₂) :
    AreIsomorphicFactorizations H₁ H₂ ↔
      ∃ e : V₁ ≃ V₂, Set.range (fun i ↦ (H₁ i).map e.toEmbedding) = Set.range H₂ := by
  refine ⟨fun ⟨iso⟩ ↦ ⟨iso.toEquiv, range_map_factor_eq iso⟩, fun ⟨e, hrange⟩ ↦ ?_⟩
  have : Nonempty V₂ := ‹Nonempty V₁›.map e
  let f₁ : ι₁ → SimpleGraph V₂ := fun i ↦ (H₁ i).map e.toEmbedding
  have hf₁_inj : Function.Injective f₁ := fun i j hij ↦
    IsKFactorization.injective hH₁ Nat.one_pos <| by
    ext u v
    have h1 : (f₁ i).Adj (e u) (e v) ↔ (f₁ j).Adj (e u) (e v) := by rw [hij]
    rwa [map_adj_equiv, map_adj_equiv] at h1
  let setEq : Set.range f₁ ≃ Set.range H₂ :=
    ⟨fun x ↦ ⟨x.val, hrange ▸ x.property⟩, fun y ↦ ⟨y.val, hrange.symm ▸ y.property⟩, fun _ ↦ rfl,
        fun _ ↦ rfl⟩
  let π : ι₁ ≃ ι₂ := (Equiv.ofInjective f₁ hf₁_inj).trans
    (setEq.trans (Equiv.ofInjective H₂ (IsKFactorization.injective hH₂ Nat.one_pos)).symm)
  have hπ : ∀ i : ι₁, H₂ (π i) = f₁ i := fun i ↦ congrArg Subtype.val
    ((Equiv.ofInjective H₂ (IsKFactorization.injective hH₂ Nat.one_pos)).apply_symm_apply
      (setEq (Equiv.ofInjective f₁ hf₁_inj i)))
  exact ⟨⟨e, π, fun i u v ↦ by rw [hπ i]; exact (map_adj_equiv (H₁ i) e u v).symm⟩⟩

private lemma range_map_comp_eq (e₁ : V₁ ≃ V₂) (e₂ : V₂ ≃ V₃)
    (h : Set.range (fun i ↦ (H₁ i).map e₁.toEmbedding) = Set.range H₂) :
    Set.range (fun i ↦ (H₁ i).map (e₁.trans e₂).toEmbedding) =
      Set.range (fun j ↦ (H₂ j).map e₂.toEmbedding) := by
  ext K
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · rcases (h ▸ Set.mem_range_self i : (H₁ i).map e₁.toEmbedding ∈ Set.range H₂) with ⟨j, hj⟩
    exact ⟨j, by dsimp only at hi ⊢; rw [← hi, map_trans_equiv, hj]⟩
  · rcases (h.symm ▸ Set.mem_range_self j :
      H₂ j ∈ Set.range (fun i ↦ (H₁ i).map e₁.toEmbedding)) with ⟨i, hi⟩
    dsimp only at hi hj
    exact ⟨i, by dsimp only; rw [← hj, map_trans_equiv, hi]⟩

/-- The **automorphism group** of a graph family `H : ι → SimpleGraph V`, consisting of all
permutations `σ : Equiv.Perm V` that preserve the set of factors `Set.range H`. -/
def factorizationAutGroup (H : ι → SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {σ : Equiv.Perm V | Set.range (fun i ↦ (H i).map σ.toEmbedding) = Set.range H}
  one_mem' := by ext K; simp
  mul_mem' := fun {σ τ} hσ hτ ↦ by
    have hcomp : ∀ G : SimpleGraph V,
        G.map (σ * τ).toEmbedding = (G.map τ.toEmbedding).map σ.toEmbedding := fun G ↦ by
      ext x y; obtain ⟨a, rfl⟩ := (σ * τ).surjective x; obtain ⟨b, rfl⟩ := (σ * τ).surjective y
      exact (map_adj_apply (f := (σ * τ).toEmbedding) (G := G)).trans
        ((map_adj_apply (f := σ.toEmbedding) (G := G.map τ.toEmbedding) (a := τ a) (b := τ b)).trans
          (map_adj_apply (f := τ.toEmbedding) (G := G))).symm
    ext K
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hK ↦ ?_⟩
    · rcases (hτ ▸ Set.mem_range_self i : (H i).map τ.toEmbedding ∈ Set.range H) with ⟨j, hj⟩
      have hmem : (H j).map σ.toEmbedding ∈ Set.range H := hσ ▸ Set.mem_range_self j
      rwa [show K = (H j).map σ.toEmbedding by dsimp only at hi; rw [← hi, hcomp, ← hj]]
    · rcases (hσ.symm ▸ hK : K ∈ Set.range (fun j ↦ (H j).map σ.toEmbedding)) with ⟨j, rfl⟩
      rcases (hτ.symm ▸ Set.mem_range_self j :
        H j ∈ Set.range (fun i ↦ (H i).map τ.toEmbedding)) with ⟨i, hi⟩
      dsimp only at hi; exact ⟨i, by dsimp only; rw [hcomp, hi]⟩
  inv_mem' := fun {σ} hσ ↦ by
    have hinv : ∀ G : SimpleGraph V, (G.map σ.toEmbedding).map σ⁻¹.toEmbedding = G :=
      fun G ↦ by ext u v; simp
    ext K
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rcases (hσ.symm ▸ Set.mem_range_self j :
        H j ∈ Set.range (fun i ↦ (H i).map σ.toEmbedding)) with ⟨i, hi⟩
      dsimp only at hi hj; exact ⟨i, by rw [← hj, ← hi, hinv]⟩
    · rcases (hσ ▸ Set.mem_range_self i : (H i).map σ.toEmbedding ∈ Set.range H) with ⟨j, hj⟩
      exact ⟨j, by dsimp only; rw [← hi, hj, hinv]⟩

/-- Membership characterization for `PaperLib.SimpleGraph.factorizationAutGroup`. -/
@[simp, grind =] theorem mem_factorizationAutGroup_iff {H : ι → SimpleGraph V} {σ : Equiv.Perm V} :
    σ ∈ factorizationAutGroup H ↔
      Set.range (fun i ↦ (H i).map σ.toEmbedding) = Set.range H := by exact Iff.rfl

/-- The underlying vertex permutation of any self-`FactorizationIso` lies in
`factorizationAutGroup H`. -/
theorem FactorizationIso.toEquiv_mem_factorizationAutGroup {H : ι → SimpleGraph V}
    (e : FactorizationIso H H) : e.toEquiv ∈ factorizationAutGroup H := range_map_factor_eq e

/-- On a nonempty vertex type, every element `σ ∈ factorizationAutGroup H` of a `1`-factorization
lifts to a `FactorizationIso H H` with underlying permutation `σ`. -/
noncomputable def IsKFactorization.factorizationIsoOfMemAutGroup [Nonempty V]
    {G : SimpleGraph V} {H : ι → SimpleGraph V} (hH : G.IsKFactorization 1 H)
    {σ : Equiv.Perm V} (hσ : σ ∈ factorizationAutGroup H) : FactorizationIso H H := by
  have hH_inj : Function.Injective H := IsKFactorization.injective hH Nat.one_pos
  let f : ι → SimpleGraph V := fun i ↦ (H i).map σ.toEmbedding
  have hf_inj : Function.Injective f := fun i j hij ↦ hH_inj <| by
    ext u v
    have h1 : (f i).Adj (σ u) (σ v) ↔ (f j).Adj (σ u) (σ v) := by rw [hij]
    exact (map_adj_apply (f := σ.toEmbedding) (G := H i)).symm.trans
      (h1.trans (map_adj_apply (f := σ.toEmbedding) (G := H j)))
  let setEq : Set.range f ≃ Set.range H :=
    ⟨fun x ↦ ⟨x.val, hσ ▸ x.property⟩, fun y ↦ ⟨y.val, hσ.symm ▸ y.property⟩, fun _ ↦ rfl, fun _ ↦
        rfl⟩
  let π : ι ≃ ι := (Equiv.ofInjective f hf_inj).trans
    (setEq.trans (Equiv.ofInjective H hH_inj).symm)
  exact ⟨σ, π, fun i u v ↦ by
    have hπ : H (π i) = f i := congrArg Subtype.val
      ((Equiv.ofInjective H hH_inj).apply_symm_apply (setEq (Equiv.ofInjective f hf_inj i)))
    rw [hπ]; exact (map_adj_apply (f := σ.toEmbedding) (G := H i) (a := u) (b := v)).symm⟩

/-- The vertex permutation of `hH.factorizationIsoOfMemAutGroup hσ` is `σ`. -/
@[simp] theorem IsKFactorization.factorizationIsoOfMemAutGroup_toEquiv [Nonempty V]
    {G : SimpleGraph V} {H : ι → SimpleGraph V} (hH : G.IsKFactorization 1 H)
    {σ : Equiv.Perm V} (hσ : σ ∈ factorizationAutGroup H) :
    (IsKFactorization.factorizationIsoOfMemAutGroup hH hσ).toEquiv = σ := by rfl

/-- Conjugating an automorphism of `H₂` by a `FactorizationIso H₁ H₂` yields an automorphism of
`H₁`. -/
theorem FactorizationIso.conj_mem_factorizationAutGroup (e : FactorizationIso H₁ H₂)
    {σ : Equiv.Perm V₂} (hσ : σ ∈ factorizationAutGroup H₂) :
    e.toEquiv.trans (σ.trans e.toEquiv.symm) ∈ factorizationAutGroup H₁ := by
  rw [mem_factorizationAutGroup_iff] at hσ ⊢
  have h1 : Set.range (fun i ↦ (H₁ i).map (e.toEquiv.trans σ).toEmbedding) = Set.range H₂ :=
    (range_map_comp_eq e.toEquiv σ (range_map_factor_eq e)).trans hσ
  change Set.range (fun i ↦ (H₁ i).map ((e.toEquiv.trans σ).trans e.toEquiv.symm).toEmbedding) = _
  exact (range_map_comp_eq (e.toEquiv.trans σ) e.toEquiv.symm h1).trans
    (range_map_factor_eq e.symm)

/-- Conjugating an automorphism of `H₁` by a `FactorizationIso H₁ H₂` yields an automorphism of
`H₂`. -/
theorem FactorizationIso.conj_symm_mem_factorizationAutGroup (e : FactorizationIso H₁ H₂)
    {τ : Equiv.Perm V₁} (hτ : τ ∈ factorizationAutGroup H₁) :
    e.toEquiv.symm.trans (τ.trans e.toEquiv) ∈ factorizationAutGroup H₂ :=
  e.symm.conj_mem_factorizationAutGroup hτ

end FactorizationIso

section FixedPoints

variable {V ι : Type*}

/-- If `H` is a `1`-factorization of the complete graph `⊤` such that the union of every triple of
pairwise distinct factors is connected, then any automorphism in `factorizationAutGroup H` fixing
three pairwise distinct vertices must be the identity. -/
theorem eq_one_of_three_fixed_points_of_sup_three_connected {H : ι → SimpleGraph V}
    (hH : (⊤ : SimpleGraph V).IsKFactorization 1 H)
    (hconn : ∀ ⦃i j k : ι⦄, i ≠ j → i ≠ k → j ≠ k → (H i ⊔ H j ⊔ H k).Connected)
    {α : Equiv.Perm V} (hα : α ∈ factorizationAutGroup H)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : α u = u) (hv : α v = v) (hw : α w = w) : α = 1 := by
  have : Nonempty V := ⟨u⟩
  let iso := IsKFactorization.factorizationIsoOfMemAutGroup hH hα
  let π := iso.indexEquiv
  have hmap : ∀ i x y, (H i).Adj x y ↔ (H (π i)).Adj (α x) (α y) := iso.map_adj_iff
  have hex_edge : ∀ a b : V, a ≠ b → ∃ i : ι, (H i).Adj a b := fun a b hab ↦
    iSup_adj.mp (hH.iSup_eq.symm ▸ hab)
  obtain ⟨i₁, hi₁⟩ := hex_edge u v huv; obtain ⟨i₂, hi₂⟩ := hex_edge u w huw
  obtain ⟨i₃, hi₃⟩ := hex_edge v w hvw
  have huniq : ∀ (i : ι) (a b c : V), (H i).Adj a b → (H i).Adj a c → b = c := fun i a b c hab hac ↦
    Set.encard_le_one_iff.mp ((hH.isKFactor i).encard_neighborSet a).le b c hab hac
  have hi₁₂ : i₁ ≠ i₂ := fun h ↦ hvw (huniq i₁ u v w hi₁ (h ▸ hi₂))
  have hi₁₃ : i₁ ≠ i₃ := fun h ↦ huw (huniq i₁ v u w hi₁.symm (h ▸ hi₃))
  have hi₂₃ : i₂ ≠ i₃ := fun h ↦ huv (huniq i₂ w u v hi₂.symm (h ▸ hi₃.symm))
  have hfix_idx : ∀ (i : ι) (a b : V), (H i).Adj a b → α a = a → α b = b → π i = i := by
    intro i a b hab ha hb
    by_contra hne
    exact disjoint_left.mp (hH.pairwise_disjoint hne) a b
      (by rw [← ha, ← hb]; exact (hmap i a b).mp hab) hab
  have hπ₁ := hfix_idx i₁ u v hi₁ hu hv; have hπ₂ := hfix_idx i₂ u w hi₂ hu hw
  have hπ₃ := hfix_idx i₃ v w hi₃ hv hw
  have hstep : ∀ x y : V, (H i₁ ⊔ H i₂ ⊔ H i₃).Adj x y → α x = x → α y = y := by
    intro x y hxy hx
    have hfix_one : ∀ i : ι, π i = i → (H i).Adj x y → α y = y := fun i hπi hi ↦
      huniq i x (α y) y (by rw [← hπi, ← hx]; exact (hmap i x y).mp hi) hi
    rw [SimpleGraph.sup_adj, SimpleGraph.sup_adj] at hxy
    exact hxy.elim (fun h ↦ h.elim (hfix_one i₁ hπ₁) (hfix_one i₂ hπ₂)) (hfix_one i₃ hπ₃)
  have hreach : ∀ {x y : V}, (H i₁ ⊔ H i₂ ⊔ H i₃).Reachable x y → α x = x → α y = y := by
    intro x y ⟨p⟩; induction p with
    | nil => exact id
    | @cons a b c hab _ ih => exact fun ha ↦ ih (hstep a b hab ha)
  ext y; exact hreach ((hconn hi₁₂ hi₁₃ hi₂₃).preconnected u y) hu

/-- Cardinality form of `eq_one_of_three_fixed_points_of_sup_three_connected`: on a finite vertex
type, any non-identity automorphism of a `1`-factorization of `⊤` whose triple-factor unions are
connected fixes at most `2` vertices. -/
theorem ncard_fixedPoints_le_two_of_ne_one [Finite V] {H : ι → SimpleGraph V}
    (hH : (⊤ : SimpleGraph V).IsKFactorization 1 H)
    (hconn : ∀ ⦃i j k : ι⦄, i ≠ j → i ≠ k → j ≠ k → (H i ⊔ H j ⊔ H k).Connected)
    {α : Equiv.Perm V} (hα : α ∈ factorizationAutGroup H) (hne : α ≠ 1) :
    {v : V | α v = v}.ncard ≤ 2 := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let s : Finset V := Finset.univ.filter (fun v ↦ α v = v)
  rw [show ({v : V | α v = v} : Set V) = (s : Set V) by ext v; simp [s], Set.ncard_coe_finset]
  by_contra hgt
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp (by omega : 2 < s.card)
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv hw
  exact hne (eq_one_of_three_fixed_points_of_sup_three_connected hH hconn hα huv huw hvw hu hv hw)

/-- Any automorphism of a perfect `1`-factorization of the complete graph `⊤` fixing three
pairwise distinct vertices is the identity. -/
theorem IsPerfectOneFactorization.eq_one_of_three_fixed_points [Fintype V] [DecidableEq V]
    {H : ι → SimpleGraph V} (hH : IsPerfectOneFactorization (⊤ : SimpleGraph V) H)
    {α : Equiv.Perm V} (hα : α ∈ factorizationAutGroup H)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : α u = u) (hv : α v = v) (hw : α w = w) : α = 1 :=
  eq_one_of_three_fixed_points_of_sup_three_connected hH.isKFactorization
    (fun _ _ _ hij _ _ ↦ connected_mono (hH.isHamiltonian_sup hij).connected le_sup_left)
    hα huv huw hvw hu hv hw

/-- Any non-identity automorphism of a perfect `1`-factorization of the complete graph `⊤` fixes
at most two vertices. -/
theorem IsPerfectOneFactorization.ncard_fixedPoints_le_two [Fintype V] [DecidableEq V]
    {H : ι → SimpleGraph V} (hH : IsPerfectOneFactorization (⊤ : SimpleGraph V) H)
    {α : Equiv.Perm V} (hα : α ∈ factorizationAutGroup H) (hne : α ≠ 1) :
    {v : V | α v = v}.ncard ≤ 2 :=
  ncard_fixedPoints_le_two_of_ne_one hH.isKFactorization
    (fun _ _ _ hij _ _ ↦ connected_mono (hH.isHamiltonian_sup hij).connected le_sup_left)
    hα hne

end FixedPoints

section Witnesses

/-- Positive witness on `Option (ZMod 3)` (`K₄`): the round-robin `1`-factorization
`roundRobinFactor 1` is a perfect `1`-factorization of `⊤`. -/
theorem isPerfectOneFactorization_roundRobinFactor_one :
    IsPerfectOneFactorization (⊤ : SimpleGraph (Option (ZMod 3))) (roundRobinFactor 1) := by
  refine ⟨isKFactorization_top_option_zmod 1, fun i j hij ↦ ?_⟩
  refine IsOneFactor.isHamiltonian_sup_of_iterate_ne (isOneFactor_top_roundRobinPartner 1 i)
    (isOneFactor_top_roundRobinPartner 1 j) (by decide : Fintype.card (Option (ZMod 3)) = 2 * 2)
    le_rfl none fun k hk1 hk2 ↦ ?_
  have hk : k = 1 := by omega
  subst hk
  simp only [Function.iterate_one, Function.comp_apply, roundRobinPartner_none,
    roundRobinPartner_some_of_ne 1 hij, ne_eq, reduceCtorEq, not_false_eq_true]

/-- Positive witness on `Fin 4`: `⊤ : SimpleGraph (Fin 4)` admits a perfect `1`-factorization
indexed by `Fin 3`. -/
theorem exists_isPerfectOneFactorization_top_fin_four :
    ∃ H : Fin 3 → SimpleGraph (Fin 4),
      IsPerfectOneFactorization (⊤ : SimpleGraph (Fin 4)) H :=
  ⟨_, (isPerfectOneFactorization_roundRobinFactor_one.comp_equiv
    (ZMod.finEquiv 3).toEquiv).congr (Iso.completeGraph (Fintype.equivOfCardEq (by decide)))⟩

/-- Negative witness on `Option (ZMod 9)` (`K₁₀`): the round-robin `1`-factorization
`roundRobinFactor 4` is not perfect, because factors `0` and `3` contain the `4`-cycle
`none — some 0 — some 6 — some 3 — none`. -/
theorem not_isPerfectOneFactorization_roundRobinFactor_four :
    ¬ IsPerfectOneFactorization (⊤ : SimpleGraph (Option (ZMod 9))) (roundRobinFactor 4) := by
  intro hperf
  have h03 : (0 : ZMod 9) ≠ 3 := by decide
  have horb := (IsOneFactor.isHamiltonian_sup_iff_iterate_ne
    (isOneFactor_top_roundRobinPartner 4 0) (isOneFactor_top_roundRobinPartner 4 3)
    (by decide : Fintype.card (Option (ZMod 9)) = 2 * 5)
    (by decide) none).mp (hperf.isHamiltonian_sup h03) 2 (by decide) (by decide)
  apply horb
  change roundRobinPartner 4 3 (roundRobinPartner 4 0
    (roundRobinPartner 4 3 (roundRobinPartner 4 0 none))) = none
  rw [roundRobinPartner_none, roundRobinPartner_some_of_ne 4 h03,
    show (2 : ZMod 9) * 3 - 0 = 6 by decide, roundRobinPartner_some_of_ne 4 (by decide),
    show (2 : ZMod 9) * 0 - 6 = 3 by decide, roundRobinPartner_some_self]

/-- Negative witness for `AreIsomorphicFactorizations` on the nontrivial carrier `Option (ZMod 3)`
indexed by `ZMod 3`: the empty-graph family is not isomorphic to `roundRobinFactor 1`. -/
theorem not_areIsomorphicFactorizations_bot_roundRobinFactor_one :
    ¬ AreIsomorphicFactorizations
        (fun _ : ZMod 3 ↦ (⊥ : SimpleGraph (Option (ZMod 3)))) (roundRobinFactor 1) := fun ⟨iso⟩ ↦
  (bot_adj _ _).mp ((iso.symm.map_adj_iff 0 none (some 0)).mp (by simp [roundRobinFactor_adj]))

/-- Negative witness between genuine `1`-factorizations: `roundRobinFactor 1` (on `K₄`) and
`roundRobinFactor 4` (on `K₁₀`) are not isomorphic factorizations. -/
theorem not_areIsomorphicFactorizations_roundRobinFactor_one_four :
    ¬ AreIsomorphicFactorizations (roundRobinFactor 1) (roundRobinFactor 4) := fun ⟨iso⟩ ↦ by
  have h := Fintype.card_congr iso.toEquiv; revert h; decide

/-- Sharpness witness for the two-fixed-point bound on `Option (ZMod 3)` (`K₄`): the negation
involution `none ↦ none`, `some x ↦ some (-x)` is a non-identity automorphism of
`roundRobinFactor 1` with exactly `2` fixed points (`none` and `some 0`). -/
private theorem witness_neg_mem_factorizationAutGroup_ncard_fixedPoints_eq_two :
    let α : Equiv.Perm (Option (ZMod 3)) := Equiv.optionCongr (Equiv.neg (ZMod 3))
    α ∈ factorizationAutGroup (roundRobinFactor 1) ∧ α ≠ 1 ∧
      {v : Option (ZMod 3) | α v = v}.ncard = 2 := by
  let α : Equiv.Perm (Option (ZMod 3)) := Equiv.optionCongr (Equiv.neg (ZMod 3))
  have hcomm : ∀ (i : ZMod 3) (v : Option (ZMod 3)),
      roundRobinPartner 1 (-i) (α v) = α (roundRobinPartner 1 i v) := by
    intro i v
    rcases v with _ | x
    · simp [α]
    · by_cases hxi : x = i
      · subst hxi; simp [α]
      · have hneg : -x ≠ -i := fun h ↦ hxi (neg_injective h)
        simp only [α, Equiv.optionCongr_apply, Option.map_some, Equiv.neg_apply,
          roundRobinPartner_some_of_ne 1 hxi, roundRobinPartner_some_of_ne 1 hneg,
          Option.some.injEq]
        ring
  let iso : FactorizationIso (roundRobinFactor 1) (roundRobinFactor 1) :=
    ⟨α, Equiv.neg (ZMod 3), fun i u v ↦ by
      simp only [roundRobinFactor_adj, Equiv.neg_apply, hcomm]; exact α.injective.eq_iff.symm⟩
  have hne : α ≠ 1 := fun h ↦ by
    have h1 : (-1 : ZMod 3) = 1 :=
      Option.some.inj (congrArg (fun f : Equiv.Perm (Option (ZMod 3)) ↦ f (some 1)) h)
    revert h1; decide
  have hneg_eq : ∀ x : ZMod 3, -x = x ↔ x = 0 := by decide
  have hset : {v : Option (ZMod 3) | α v = v} = {none, some 0} := by
    ext v
    rcases v with _ | x
    · simp [α]
    · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq,
        Option.some.injEq, false_or, α, Equiv.optionCongr_apply, Option.map_some, Equiv.neg_apply]
      exact hneg_eq x
  exact ⟨iso.toEquiv_mem_factorizationAutGroup, hne, by rw [hset, Set.ncard_pair (by decide)]⟩

end Witnesses

end PaperLib.SimpleGraph

namespace PaperLib.MulAction

open _root_.MulAction

/-- **Frobenius-type unique regular subgroup lemma**: if `H` is a subgroup of `Equiv.Perm X` on a
finite set `X` such that every non-identity element of `H` fixes at most one point, and `T₁, T₂`
are regular subgroups of `H` (each of cardinality `Fintype.card X` acting freely on `X`), then
`T₁ = T₂`. -/
theorem eq_of_regular_of_fixedPoints_le_one {X : Type*} [Fintype X]
    {H T₁ T₂ : Subgroup (Equiv.Perm X)} (hT₁H : T₁ ≤ H) (hT₂H : T₂ ≤ H)
    (hfix : ∀ h ∈ H, h ≠ 1 → ∀ x y : X, h x = x → h y = y → x = y)
    (hT₁_card : Nat.card T₁ = Fintype.card X)
    (hT₁_free : ∀ t ∈ T₁, t ≠ 1 → ∀ x : X, t x ≠ x)
    (hT₂_card : Nat.card T₂ = Fintype.card X)
    (hT₂_free : ∀ t ∈ T₂, t ≠ 1 → ∀ x : X, t x ≠ x) : T₁ = T₂ := by
  classical
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (hT₁_card ▸ Nat.card_pos : 0 < Fintype.card X)
  have htrans : ∀ x : X, ∃ g ∈ H, g x₀ = x := by
    have hinj : Function.Injective (fun t : T₁ ↦ t.val x₀) := fun a b hab ↦ by
      by_contra hne
      exact hT₁_free _ (T₁.mul_mem (T₁.inv_mem b.property) a.property)
        (fun h1 ↦ hne (Subtype.ext (inv_mul_eq_one.mp h1).symm)) x₀
        (by simp [Equiv.Perm.mul_apply, hab])
    have hsurj := ((Fintype.bijective_iff_injective_and_card (fun t : T₁ ↦ t.val x₀)).mpr
      ⟨hinj, by rw [← Nat.card_eq_fintype_card, hT₁_card]⟩).2
    exact fun x ↦ let ⟨t, ht⟩ := hsurj x; ⟨t.val, hT₁H t.property, ht⟩
  let HF : Finset (Equiv.Perm X) := Finset.univ.filter (fun h ↦ h ∈ H)
  let S : X → Finset (Equiv.Perm X) := fun x ↦ HF.filter (fun h ↦ h x = x)
  let C : X → Finset (Equiv.Perm X) := fun x ↦ HF.filter (fun h ↦ h x₀ = x)
  have hS_card : ∀ x : X, (S x).card = (S x₀).card := fun x ↦ by
    obtain ⟨g, hgH, hgx⟩ := htrans x
    have hg' : g⁻¹ x = x₀ := by rw [← hgx]; simp
    refine Finset.card_bij' (fun h _ ↦ g⁻¹ * h * g) (fun k _ ↦ g * k * g⁻¹)
      (fun h hh ↦ ?_) (fun k hk ↦ ?_)
      (fun _ _ ↦ by simp [mul_assoc]) (fun _ _ ↦ by simp [mul_assoc])
    · simp only [S, HF, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact ⟨H.mul_mem (H.mul_mem (H.inv_mem hgH) hh.1) hgH, by
        simp [Equiv.Perm.mul_apply, hgx, hh.2, hg']⟩
    · simp only [S, HF, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨H.mul_mem (H.mul_mem hgH hk.1) (H.inv_mem hgH), by
        simp [Equiv.Perm.mul_apply, hg', hk.2, hgx]⟩
  have hC_card : ∀ x : X, (C x).card = (S x₀).card := fun x ↦ by
    obtain ⟨g, hgH, hgx⟩ := htrans x
    refine Finset.card_bij' (fun h _ ↦ g⁻¹ * h) (fun k _ ↦ g * k)
      (fun h hh ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    · simp only [C, S, HF, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact ⟨H.mul_mem (H.inv_mem hgH) hh.1, by simp [Equiv.Perm.mul_apply, hh.2, ← hgx]⟩
    · simp only [C, S, HF, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨H.mul_mem hgH hk.1, by simp [Equiv.Perm.mul_apply, hk.2, hgx]⟩
  have hC_disj : ((Finset.univ : Finset X) : Set X).PairwiseDisjoint C := fun x _ y _ hxy ↦
    Finset.disjoint_left.mpr fun h hx hy ↦ by
      simp only [C, Finset.mem_filter] at hx hy; exact hxy (hx.2.symm.trans hy.2)
  have hHF_card : HF.card = Fintype.card X * (S x₀).card := by
    rw [show HF = Finset.univ.biUnion C by ext h; simp [C, HF], Finset.card_biUnion hC_disj]
    simp [hC_card, Finset.sum_const]
  let D : X → Finset (Equiv.Perm X) := fun x ↦ (S x).erase 1
  have h1_mem_S : ∀ x : X, (1 : Equiv.Perm X) ∈ S x := fun x ↦ by simp [S, HF, H.one_mem]
  have hD_disj : ((Finset.univ : Finset X) : Set X).PairwiseDisjoint D := fun x _ y _ hxy ↦
    Finset.disjoint_left.mpr fun h hx hy ↦ by
      simp only [D, S, HF, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact hxy (hfix h hx.2.1 hx.1 x y hx.2.2 hy.2.2)
  let U : Finset (Equiv.Perm X) := Finset.univ.biUnion D
  have hU_sub : U ⊆ HF := fun h hh ↦ by
    rcases Finset.mem_biUnion.mp hh with ⟨x, -, hx⟩
    exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
  have hU_card : U.card = Fintype.card X * ((S x₀).card - 1) := by
    rw [Finset.card_biUnion hD_disj]
    simp [D, Finset.card_erase_of_mem (h1_mem_S _), hS_card, Finset.sum_const]
  let K : Finset (Equiv.Perm X) := HF \ U
  have hS0_pos : 1 ≤ (S x₀).card := Finset.one_le_card.mpr ⟨1, h1_mem_S x₀⟩
  have hK_card : K.card = Fintype.card X := by
    rw [Finset.card_sdiff_of_subset hU_sub, hHF_card, hU_card]
    have hmul : Fintype.card X * ((S x₀).card - 1) + Fintype.card X =
        Fintype.card X * (S x₀).card := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hS0_pos]
    omega
  have hsub_K : ∀ (T : Subgroup (Equiv.Perm X)),
      T ≤ H → (∀ t ∈ T, t ≠ 1 → ∀ x : X, t x ≠ x) →
      Nat.card T = Fintype.card X → Finset.univ.filter (fun t ↦ t ∈ T) = K := by
    intro T hTH hTfree hTcard
    refine Finset.eq_of_subset_of_card_le (fun t ht ↦ ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTH ht⟩, fun hU ↦ ?_⟩
      rcases Finset.mem_biUnion.mp hU with ⟨x, -, hx⟩
      simp only [D, S, HF, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hTfree t ht hx.1 x hx.2.2
    · rw [hK_card, ← hTcard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  ext t
  simpa using Finset.ext_iff.mp
    ((hsub_K T₁ hT₁H hT₁_free hT₁_card).trans (hsub_K T₂ hT₂H hT₂_free hT₂_card).symm) t

end PaperLib.MulAction
