module

public import PaperLib.Combinatorics.Hypergraph.DegreePower
public import PaperLib.Combinatorics.Hypergraph.TuranDensity

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Basic

/-!
# Degenerate Hypergraph Turán Families and Semibipartite Zarankiewicz Bounds

This module develops Erdős's 1964 characterization of Turán-degenerate uniform hypergraph families,
the power-saving Turán exponent bound for degenerate families, the canonical degenerate hypergraph
Turán exponent conjecture predicate, and explicit factorial and semibipartite Zarankiewicz upper
bounds for complete `r`-partite `r`-uniform hypergraphs `K^{(r)}_{s_0, …, s_{r-1}}`, all proved
under standard Lean axioms.

## Main declarations

- `TauCeti.UniformHypergraph.IsTuranDegenerate`, `isTuranDegenerate_def`, `isTuranDegenerate_iff`
- `TauCeti.UniformHypergraph.embeds_completeMultipartite_of_isPartite`,
  `isTuranDegenerate_iff_exists_isPartite`, `isTuranDegenerate_singletonFamily_iff`,
  `not_isPartite_complete_of_lt`, `not_isTuranDegenerate_singletonFamily_complete`,
  `exists_turanNumber_le_rpow_of_isTuranDegenerate`
- `TauCeti.UniformHypergraph.DegenerateExponentConjecture`, `degenerateExponentConjecture_def`,
  `degenerateExponentConjecture_iff`, `finite_singletonFamily`,
  `DegenerateExponentConjecture.singleTuranNumber_rpow`
- `TauCeti.UniformHypergraph.RationalExponentConjecture`, `rationalExponentConjecture_def`,
  `rationalExponentConjecture_iff`,
  `not_tendsto_turanNumber_pos_of_exists_card_edges_le_one`
- `TauCeti.UniformHypergraph.card_edges_le_factorial_of_not_embeds_completeMultipartite`,
  `card_edges_semibipartite_le_of_not_embeds_completeMultipartite`,
  `semibipartiteTuranNumber_completeMultipartite_le`,
  `semibipartiteTuranNumber_ones_eq_zero`,
  `mul_choose_le_semibipartiteTuranNumber`

## References

- P. Erdős, *On extremal problems of graphs and generalized graphs*, Israel J. Math. **2** (1964),
  183–190.
- Z. Füredi and M. Simonovits, *The history of degenerate (bipartite) extremal graph problems*, in
  *Erdős Centennial*, Bolyai Soc. Math. Stud. **25**, Springer (2013), 169–264.
- T. Kővári, V. T. Sós, and P. Turán, *On a problem of K. Zarankiewicz*, Colloq. Math. **3**
  (1954), 50–57.
- P. Keevash, *Hypergraph Turán problems*, in *Surveys in Combinatorics 2011*, London Math. Soc.
  Lecture Note Ser. **392**, Cambridge University Press (2011), 83–139.
* Jun Gao, Xizhi Liu, Jie Ma, Oleg Pikhurko, *Phase Transition of Degenerate Turán Problems in
  \({p}\)-Norms*, arXiv:2411.15579 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Filter

namespace TauCeti.UniformHypergraph

/-! ### 1. Turán-Degenerate Hypergraph Families and Erdős's Characterization -/

section DegenerateFamilies

/-- A forbidden family `ℱ` of `r`-uniform hypergraphs is **Turán-degenerate** if its Turán density
vanishes (`turanDensity r ℱ = 0`). -/
def IsTuranDegenerate (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : Prop :=
  turanDensity r ℱ = 0

/-- Definitional unfolding of `IsTuranDegenerate r ℱ`. -/
lemma isTuranDegenerate_def (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    IsTuranDegenerate r ℱ = (turanDensity r ℱ = 0) := by rfl

/-- Characterization of `IsTuranDegenerate r ℱ` as vanishing Turán density. -/
@[simp, grind =]
lemma isTuranDegenerate_iff {r : ℕ} {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} :
    IsTuranDegenerate r ℱ ↔ turanDensity r ℱ = 0 := Iff.rfl

private lemma embeds_trans_aux {r : ℕ} {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph r U} {G : UniformHypergraph r V} {H : UniformHypergraph r W}
    (h₁ : F.Embeds G) (h₂ : G.Embeds H) : F.Embeds H := by
  rcases embeds_iff.mp h₁ with ⟨_, hf⟩
  rcases embeds_iff.mp h₂ with ⟨_, hg⟩
  exact (hg.comp hf).embeds

/-- Every finite `r`-partite `r`-uniform hypergraph `F` on `V` embeds into the balanced complete
`r`-partite `r`-uniform hypergraph with parts of size `max (Fintype.card V) 1`. -/
theorem embeds_completeMultipartite_of_isPartite {r : ℕ} {V : Type*} [Fintype V]
    {F : UniformHypergraph r V} (hF : F.IsPartite) :
    F.Embeds (completeMultipartite (fun _ : Fin r ↦ max (Fintype.card V) 1)) := by
  rcases isPartite_iff.mp hF with ⟨c, hc⟩
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V → Σ _ : Fin r, Fin (max (Fintype.card V) 1) :=
    fun v ↦ ⟨c v, Fin.castLE (le_max_left _ _) (φ v)⟩
  have hf_inj : Function.Injective f := by
    intro u v hEq
    have hsnd : Fin.castLE (le_max_left (Fintype.card V) 1) (φ u) =
        Fin.castLE (le_max_left (Fintype.card V) 1) (φ v) :=
      eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
    exact φ.injective (Fin.castLE_injective _ hsnd)
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hf_inj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have hex : ∀ i : Fin r, ∃ u ∈ e, c u = i := by
    classical
    have himg : e.image c = univ := by
      apply eq_univ_of_card
      rw [card_image_of_injOn (hc e he), F.edge_card e he, Fintype.card_fin]
    intro i
    exact mem_image.mp (himg ▸ mem_univ i)
  choose u hu_mem hu_col using hex
  rw [mem_completeMultipartite_edges_iff]
  refine ⟨fun i ↦ Fin.castLE (le_max_left _ _) (φ (u i)), ?_⟩
  ext p
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨u i, hu_mem i, Sigma.ext (hu_col i) HEq.rfl⟩
  · rintro ⟨v, hve, rfl⟩
    have huv : u (c v) = v := hc e he (hu_mem (c v)) hve (hu_col (c v))
    refine ⟨c v, ?_⟩
    dsimp only [f]
    rw [huv]

private lemma exists_turanNumber_le_rpow_of_exists_isPartite {r : ℕ} (hr : 2 ≤ r)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (h : ∃ G ∈ ℱ, G.2.IsPartite) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, (turanNumber r ℱ n : ℝ) ≤ C * (n : ℝ) ^ ((r : ℝ) - δ) := by
  rcases h with ⟨G, hGℱ, hGpart⟩
  let s : Fin r → ℕ := fun _ ↦ max G.1 1
  have hs : ∀ i, 0 < s i := fun _ ↦ by dsimp only [s]; positivity
  have hembG : G.2.Embeds (completeMultipartite s) := by
    have h1 := embeds_completeMultipartite_of_isPartite hGpart
    rwa [Fintype.card_fin] at h1
  obtain ⟨C₀, hC₀, hbound₀⟩ :=
    exists_card_edges_le_of_not_embeds_completeMultipartite r hr s hs
  let P : ℝ := ∏ i : Fin (r - 1), (s ⟨i.val, by omega⟩ : ℝ)
  have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ by exact_mod_cast hs ⟨i.val, by omega⟩
  refine ⟨1 / P, by positivity, C₀ + 1, by linarith, fun n ↦ ?_⟩
  rcases (freeHypergraphs r ℱ n).eq_empty_or_nonempty with hemp | hne
  · rw [turanNumber_def, hemp, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · rcases Finset.exists_mem_eq_sup (freeHypergraphs r ℱ n) hne (fun H ↦ #H.edges) with
      ⟨H, hHmem, hsup⟩
    have hHfree : H.IsFree ℱ := mem_freeHypergraphs_iff.mp hHmem
    have hnot : ¬ (completeMultipartite s).Embeds H :=
      fun hemb ↦ (isFree_iff.mp hHfree) G hGℱ (embeds_trans_aux hembG hemb)
    have hle := hbound₀ H hnot
    rw [Fintype.card_fin] at hle
    rw [turanNumber_def, hsup]
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _))

/-- **Erdős's degenerate-family characterization (1964)**: for `2 ≤ r`, a family `ℱ` of `r`-uniform
hypergraphs has Turán density `0` if and only if `ℱ` contains at least one `r`-partite member. -/
theorem isTuranDegenerate_iff_exists_isPartite {r : ℕ} (hr : 2 ≤ r)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} :
    IsTuranDegenerate r ℱ ↔ ∃ G ∈ ℱ, G.2.IsPartite := by
  constructor
  · intro hdeg
    by_contra hnone
    push Not at hnone
    have hmul_top : Tendsto (fun t : ℕ ↦ r * t) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨b, fun t ht ↦ ht.trans (Nat.le_mul_of_pos_left t (by omega))⟩
    have htend :=
      (tendsto_factorial_mul_turanNumber_div_pow_turanDensity r ℱ).comp hmul_top
    rw [isTuranDegenerate_iff.mp hdeg] at htend
    have hlow : ∀ᶠ t : ℕ in atTop,
        (r.factorial : ℝ) / (r : ℝ) ^ r ≤
          (r.factorial : ℝ) * (turanNumber r ℱ (r * t) : ℝ) / ((r * t : ℕ) : ℝ) ^ r := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      let K_t := completeMultipartite (fun _ : Fin r ↦ t)
      let φ_t : (Σ _ : Fin r, Fin t) ≃ Fin (r * t) :=
        Fintype.equivFinOfCardEq (by simp)
      let H_t : UniformHypergraph r (Fin (r * t)) := K_t.mapEquiv φ_t
      have hHt_part : H_t.IsPartite :=
        IsPartite.of_embeds (K_t.isoMapEquiv φ_t).symm.isInducedEmbed.isEmbed.embeds
          (IsPartite.completeMultipartite _)
      have hHt_free : H_t.IsFree ℱ :=
        isFree_iff.mpr fun G hG hemb ↦ hnone G hG (IsPartite.of_embeds hemb hHt_part)
      have hcard_le : t ^ r ≤ turanNumber r ℱ (r * t) := by
        have hEq : #H_t.edges = t ^ r := by
          rw [card_edges_mapEquiv, card_completeMultipartite_edges, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
        exact hEq ▸ card_edges_le_turanNumber hHt_free
      have ht_pos : (0 : ℝ) < (t : ℝ) ^ r := by positivity
      have hr_pos : (0 : ℝ) < (r : ℝ) ^ r := by positivity
      calc (r.factorial : ℝ) / (r : ℝ) ^ r
          = (r.factorial : ℝ) * (t : ℝ) ^ r / ((r : ℝ) ^ r * (t : ℝ) ^ r) := by
            field_simp [ht_pos.ne', hr_pos.ne']
        _ ≤ (r.factorial : ℝ) * (turanNumber r ℱ (r * t) : ℝ) /
              ((r * t : ℕ) : ℝ) ^ r := by
            rw [Nat.cast_mul, mul_pow]
            gcongr
            exact_mod_cast hcard_le
    have hle_zero : (r.factorial : ℝ) / (r : ℝ) ^ r ≤ 0 :=
      ge_of_tendsto htend hlow
    have hpos : (0 : ℝ) < (r.factorial : ℝ) / (r : ℝ) ^ r := by
      have : 0 < r.factorial := Nat.factorial_pos r
      positivity
    linarith
  · intro hex
    rcases exists_turanNumber_le_rpow_of_exists_isPartite hr hex with ⟨δ, hδ0, C, _, hb⟩
    rw [isTuranDegenerate_iff]
    have htend0 : Tendsto (fun n : ℕ ↦ (r.factorial : ℝ) * C * (n : ℝ) ^ (-δ))
        atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop hδ0).comp tendsto_natCast_atTop_atTop).const_mul
        ((r.factorial : ℝ) * C)
    have hle : turanDensity r ℱ ≤ 0 := by
      refine le_of_tendsto_of_tendsto
        (tendsto_factorial_mul_turanNumber_div_pow_turanDensity r ℱ) htend0 ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      calc (r.factorial : ℝ) * (turanNumber r ℱ n : ℝ) / (n : ℝ) ^ r
          ≤ (r.factorial : ℝ) * (C * (n : ℝ) ^ ((r : ℝ) - δ)) / (n : ℝ) ^ r := by
            gcongr
            exact hb n
        _ = (r.factorial : ℝ) * C * ((n : ℝ) ^ ((r : ℝ) - δ) / (n : ℝ) ^ (r : ℝ)) := by
            rw [Real.rpow_natCast]
            ring
        _ = (r.factorial : ℝ) * C * (n : ℝ) ^ (-δ) := by
            rw [← Real.rpow_sub hn_pos]
            ring_nf
    exact le_antisymm hle (turanDensity_nonneg r ℱ)

/-- **Erdős's power-saving Turán bound for degenerate families (1964)**: for `2 ≤ r` and any
Turán-degenerate family `ℱ` of `r`-uniform hypergraphs, there exist `δ > 0` and `C > 0` such that
`turanNumber r ℱ n ≤ C * n ^ (r - δ)` for all `n : ℕ`. -/
theorem exists_turanNumber_le_rpow_of_isTuranDegenerate {r : ℕ} (hr : 2 ≤ r)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (h : IsTuranDegenerate r ℱ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, (turanNumber r ℱ n : ℝ) ≤ C * (n : ℝ) ^ ((r : ℝ) - δ) :=
  exists_turanNumber_le_rpow_of_exists_isPartite hr
    ((isTuranDegenerate_iff_exists_isPartite hr).mp h)

/-- For `2 ≤ r` and a finite `r`-uniform hypergraph `F`, the isomorphism class `singletonFamily F`
is Turán-degenerate if and only if `F` is `r`-partite. -/
theorem isTuranDegenerate_singletonFamily_iff {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V]
    {F : UniformHypergraph r V} :
    IsTuranDegenerate r (singletonFamily F) ↔ F.IsPartite := by
  rw [isTuranDegenerate_iff_exists_isPartite hr, singletonFamily_def]
  constructor
  · rintro ⟨G, ⟨_, hGiso⟩, hGpart⟩
    rcases isIso_iff.mp hGiso with ⟨φ⟩
    exact IsPartite.of_embeds φ.isInducedEmbed.isEmbed.embeds hGpart
  · intro hF
    classical
    let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    refine ⟨⟨Fintype.card V, F.mapEquiv φ⟩, ⟨rfl, isIso_iff.mpr ⟨F.isoMapEquiv φ⟩⟩, ?_⟩
    exact IsPartite.of_embeds (F.isoMapEquiv φ).symm.isInducedEmbed.isEmbed.embeds hF

/-- For `2 ≤ r < s`, the complete `r`-uniform hypergraph `complete r (Fin s)` is not
`r`-partite. -/
theorem not_isPartite_complete_of_lt {r s : ℕ} (hr : 2 ≤ r) (hrs : r < s) :
    ¬ (complete r (Fin s)).IsPartite := by
  intro hpart
  rcases isPartite_iff.mp hpart with ⟨c, hc⟩
  obtain ⟨x, y, hxy, hcxy⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simpa using hrs)
  have hpair : #({x, y} : Finset (Fin s)) = 2 := card_pair hxy
  have hrem : r - 2 ≤ #((univ : Finset (Fin s)) \ {x, y}) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hpair]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
  let e : Finset (Fin s) := {x, y} ∪ T
  have hdisj : Disjoint ({x, y} : Finset (Fin s)) T :=
    disjoint_left.mpr fun z hz₁ hz₂ ↦ (mem_sdiff.mp (hTsub hz₂)).2 hz₁
  have he_card : #e = r := by
    rw [card_union_of_disjoint hdisj, hpair, hTcard]
    omega
  exact hxy (hc e (mem_edges_complete.mpr he_card) (by simp [e]) (by simp [e]) hcxy)

/-- **Non-degeneracy of complete hypergraphs**: for `2 ≤ r < s`, the isomorphism family
`singletonFamily (complete r (Fin s))` is not Turán-degenerate (in particular, `π(K_s^{(r)}) > 0`
already for `s = r + 1`). -/
theorem not_isTuranDegenerate_singletonFamily_complete {r s : ℕ} (hr : 2 ≤ r) (hrs : r < s) :
    ¬ IsTuranDegenerate r (singletonFamily (complete r (Fin s))) := by
  rw [isTuranDegenerate_singletonFamily_iff hr]
  exact not_isPartite_complete_of_lt hr hrs

/-- For every finite vertex type `V`, the canonical isomorphism family `singletonFamily F` is a
finite set. -/
theorem finite_singletonFamily {r : ℕ} {V : Type*} [Fintype V] (F : UniformHypergraph r V) :
    (singletonFamily F).Finite := by
  have : Finite (UniformHypergraph r (Fin (Fintype.card V))) :=
    Finite.of_injective (fun H : UniformHypergraph r (Fin (Fintype.card V)) ↦ H.edges)
      fun H₁ H₂ h ↦ UniformHypergraph.ext h
  refine Set.Finite.subset
    (Set.finite_univ.image fun H : UniformHypergraph r (Fin (Fintype.card V)) ↦
      (⟨Fintype.card V, H⟩ : Σ m : ℕ, UniformHypergraph r (Fin m))) ?_
  intro ⟨m, H⟩ hG
  rw [singletonFamily_def] at hG
  rcases hG with ⟨rfl, _⟩
  exact ⟨H, Set.mem_univ H, rfl⟩

/-- **Hypergraph Degenerate Turán Exponent Conjecture**: for every `r ≥ 3` and every finite
Turán-degenerate family `ℱ` of `r`-uniform hypergraphs whose Turán number grows strictly faster
than the star threshold `n ^ (r - 1)` in the sense that `c₀ * n ^ (1 + α) ≤ ex(n, ℱ)` eventually
for some `α > r - 2` and `c₀ > 0`, there exist `β > 0`, `c > 0`, and `C > 0` such that
`c * n ^ (1 + β) ≤ ex(n, ℱ) ≤ C * n ^ (1 + β)` for all sufficiently large `n`.

This is the uniform-hypergraph counterpart (`r ≥ 3`) of the Erdős–Simonovits degenerate Turán
exponent conjecture; see Z. Füredi and M. Simonovits, *The history of degenerate (bipartite)
extremal graph problems*, in *Erdős Centennial*, Bolyai Soc. Math. Stud. **25**, Springer (2013),
169–264, and P. Keevash, *Hypergraph Turán problems*, in *Surveys in Combinatorics 2011*, London
Math. Soc. Lecture Note Ser. **392**, Cambridge University Press (2011), 83–139. -/
def DegenerateExponentConjecture : Prop :=
  ∀ (r : ℕ), 3 ≤ r →
    ∀ (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))),
      ℱ.Finite ∧ IsTuranDegenerate r ℱ →
      (∃ α : ℝ, (r : ℝ) - 2 < α ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
        ∀ᶠ n : ℕ in Filter.atTop, c₀ * (n : ℝ) ^ (1 + α) ≤ (turanNumber r ℱ n : ℝ)) →
      ∃ β : ℝ, 0 < β ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          c * (n : ℝ) ^ (1 + β) ≤ (turanNumber r ℱ n : ℝ) ∧
            (turanNumber r ℱ n : ℝ) ≤ C * (n : ℝ) ^ (1 + β)

/-- Definitional unfolding of `DegenerateExponentConjecture`. -/
lemma degenerateExponentConjecture_def :
    DegenerateExponentConjecture =
      (∀ (r : ℕ), 3 ≤ r →
        ∀ (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))),
          ℱ.Finite ∧ IsTuranDegenerate r ℱ →
          (∃ α : ℝ, (r : ℝ) - 2 < α ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
            ∀ᶠ n : ℕ in Filter.atTop, c₀ * (n : ℝ) ^ (1 + α) ≤ (turanNumber r ℱ n : ℝ)) →
          ∃ β : ℝ, 0 < β ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
            ∀ᶠ n : ℕ in Filter.atTop,
              c * (n : ℝ) ^ (1 + β) ≤ (turanNumber r ℱ n : ℝ) ∧
                (turanNumber r ℱ n : ℝ) ≤ C * (n : ℝ) ^ (1 + β)) := by rfl

/-- Characterization of `DegenerateExponentConjecture`. -/
@[simp]
lemma degenerateExponentConjecture_iff :
    DegenerateExponentConjecture ↔
      ∀ (r : ℕ), 3 ≤ r →
        ∀ (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))),
          ℱ.Finite ∧ IsTuranDegenerate r ℱ →
          (∃ α : ℝ, (r : ℝ) - 2 < α ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
            ∀ᶠ n : ℕ in Filter.atTop, c₀ * (n : ℝ) ^ (1 + α) ≤ (turanNumber r ℱ n : ℝ)) →
          ∃ β : ℝ, 0 < β ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
            ∀ᶠ n : ℕ in Filter.atTop,
              c * (n : ℝ) ^ (1 + β) ≤ (turanNumber r ℱ n : ℝ) ∧
                (turanNumber r ℱ n : ℝ) ≤ C * (n : ℝ) ^ (1 + β) := Iff.rfl

/-- Conditional specialization of `DegenerateExponentConjecture` to a single `r`-partite
`r`-uniform hypergraph `F` (`3 ≤ r`). -/
theorem DegenerateExponentConjecture.singleTuranNumber_rpow
    (hConj : DegenerateExponentConjecture) {r : ℕ} (hr : 3 ≤ r) {V : Type*} [Fintype V]
    {F : UniformHypergraph r V} (hF : F.IsPartite)
    (hlow : ∃ α : ℝ, (r : ℝ) - 2 < α ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ᶠ n : ℕ in Filter.atTop, c₀ * (n : ℝ) ^ (1 + α) ≤ (singleTuranNumber F n : ℝ)) :
    ∃ β : ℝ, 0 < β ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        c * (n : ℝ) ^ (1 + β) ≤ (singleTuranNumber F n : ℝ) ∧
          (singleTuranNumber F n : ℝ) ≤ C * (n : ℝ) ^ (1 + β) := by
  have hdeg : IsTuranDegenerate r (singletonFamily F) :=
    (isTuranDegenerate_singletonFamily_iff (by omega)).mpr hF
  simpa only [singleTuranNumber_def] using
    hConj r hr (singletonFamily F) ⟨finite_singletonFamily F, hdeg⟩
      (by simpa only [singleTuranNumber_def] using hlow)

/-- **Erdős–Simonovits Rational Exponent Conjecture for Graphs**: for every finite
Turán-degenerate family `ℱ` of `2`-uniform graphs in which every member `F ∈ ℱ` has at least two
edges (`2 ≤ #F.2.edges`), there exist a rational exponent `α : ℚ` and a constant `c > 0` such
that `turanNumber 2 ℱ n / n ^ (1 + (α : ℝ)) → c` as `n → ∞`. (Allowing negative `α : ℚ`, such as
`α = -1` for `{P_3, 2K_2}`, accommodates bounded Turán numbers.)

See Z. Füredi and M. Simonovits, *The history of degenerate (bipartite) extremal graph problems*,
in *Erdős Centennial*, Bolyai Soc. Math. Stud. **25**, Springer (2013), 169–264, Conjecture 1.6. -/
def RationalExponentConjecture : Prop :=
  ∀ ℱ : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m)),
    ℱ.Finite → IsTuranDegenerate 2 ℱ → (∀ F ∈ ℱ, 2 ≤ #F.2.edges) →
      ∃ (α : ℚ) (c : ℝ), 0 < c ∧
        Filter.Tendsto
          (fun n : ℕ ↦ (turanNumber 2 ℱ n : ℝ) / (n : ℝ) ^ (1 + (α : ℝ)))
          Filter.atTop (nhds c)

/-- Definitional unfolding of `RationalExponentConjecture`. -/
lemma rationalExponentConjecture_def :
    RationalExponentConjecture =
      (∀ ℱ : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m)),
        ℱ.Finite → IsTuranDegenerate 2 ℱ → (∀ F ∈ ℱ, 2 ≤ #F.2.edges) →
          ∃ (α : ℚ) (c : ℝ), 0 < c ∧
            Filter.Tendsto
              (fun n : ℕ ↦ (turanNumber 2 ℱ n : ℝ) / (n : ℝ) ^ (1 + (α : ℝ)))
              Filter.atTop (nhds c)) := by rfl

/-- Characterization of `RationalExponentConjecture`. -/
@[simp]
lemma rationalExponentConjecture_iff :
    RationalExponentConjecture ↔
      ∀ ℱ : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m)),
        ℱ.Finite → IsTuranDegenerate 2 ℱ → (∀ F ∈ ℱ, 2 ≤ #F.2.edges) →
          ∃ (α : ℚ) (c : ℝ), 0 < c ∧
            Filter.Tendsto
              (fun n : ℕ ↦ (turanNumber 2 ℱ n : ℝ) / (n : ℝ) ^ (1 + (α : ℝ)))
              Filter.atTop (nhds c) := Iff.rfl

/-- If a `2`-graph family `ℱ` contains some `F` with `#F.2.edges ≤ 1`, then `turanNumber 2 ℱ n = 0`
for all `n ≥ max F.1 2`, so `turanNumber 2 ℱ n / n ^ (1 + β)` cannot tend to any `c > 0`. -/
theorem not_tendsto_turanNumber_pos_of_exists_card_edges_le_one
    {ℱ : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m))}
    {F : Σ m : ℕ, UniformHypergraph 2 (Fin m)} (hF : F ∈ ℱ) (hE : #F.2.edges ≤ 1) :
    (∀ n : ℕ, max F.1 2 ≤ n → turanNumber 2 ℱ n = 0) ∧
      ∀ (β c : ℝ), 0 < c →
        ¬ Filter.Tendsto
            (fun n : ℕ ↦ (turanNumber 2 ℱ n : ℝ) / (n : ℝ) ^ (1 + β))
            Filter.atTop (nhds c) := by
  classical
  have hzero : ∀ n : ℕ, max F.1 2 ≤ n → turanNumber 2 ℱ n = 0 := by
    intro n hn
    have hFn : F.1 ≤ n := (le_max_left _ _).trans hn
    have h2n : 2 ≤ n := (le_max_right _ _).trans hn
    rw [turanNumber_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦ ?_)
    have hHfree := mem_freeHypergraphs_iff.mp hH
    by_contra! hHpos
    obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hHpos
    have hfreeF : ¬ F.2.Embeds H := fun hemb ↦ (isFree_iff.mp hHfree) F hF hemb
    apply hfreeF
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hE with hE0 | hE1
    · have hFempty : F.2.edges = ∅ := Finset.card_eq_zero.mp hE0
      refine embeds_iff.mpr ⟨Fin.castLE hFn, isEmbed_iff.mpr
        ⟨Fin.castLE_injective hFn, isHom_iff.mpr fun e he ↦ ?_⟩⟩
      exact absurd he (hFempty ▸ notMem_empty e)
    · obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hE1
      have he₀_mem : e₀ ∈ F.2.edges := he₀_eq ▸ mem_singleton_self e₀
      have hcard0 : #e₀ = 2 := F.2.edge_card e₀ he₀_mem
      have hcard1 : #e₁ = 2 := H.edge_card e₁ he₁
      let φ₁ : ↥e₀ ≃ ↥e₁ := Fintype.equivOfCardEq (by simp [hcard0, hcard1])
      have hc_diff : Fintype.card {x : Fin F.1 // x ∉ e₀} ≤
          Fintype.card {y : Fin n // y ∉ e₁} := by
        have h1 : Fintype.card {x : Fin F.1 // x ∉ e₀} = #(univ \ e₀) := by
          rw [Fintype.card_subtype]; congr 1; ext x; simp
        have h2 : Fintype.card {y : Fin n // y ∉ e₁} = #(univ \ e₁) := by
          rw [Fintype.card_subtype]; congr 1; ext y; simp
        rw [h1, h2, card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
          card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, hcard0, hcard1]
        omega
      obtain ⟨φ₂⟩ := Function.Embedding.nonempty_of_card_le hc_diff
      let f : Fin F.1 → Fin n := fun x ↦
        if hx : x ∈ e₀ then (φ₁ ⟨x, hx⟩).val else (φ₂ ⟨x, hx⟩).val
      refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨?_, isHom_iff.mpr fun e he ↦ ?_⟩⟩
      · intro x y hxy
        by_cases hx : x ∈ e₀ <;> by_cases hy : y ∈ e₀ <;>
          simp only [f, hx, hy, ↓reduceDIte] at hxy
        · exact congrArg Subtype.val (φ₁.injective (Subtype.ext hxy))
        · exact False.elim ((φ₂ ⟨y, hy⟩).property (hxy ▸ (φ₁ ⟨x, hx⟩).property))
        · exact False.elim ((φ₂ ⟨x, hx⟩).property (hxy.symm ▸ (φ₁ ⟨y, hy⟩).property))
        · exact congrArg Subtype.val (φ₂.injective (Subtype.ext hxy))
      · have he_eq : e = e₀ := mem_singleton.mp (by rw [← he₀_eq]; exact he)
        rw [he_eq]
        have himg : e₀.image f = e₁ := by
          ext y
          simp only [mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            simp only [f, hx, ↓reduceDIte]
            exact (φ₁ ⟨x, hx⟩).property
          · intro hy
            refine ⟨(φ₁.symm ⟨y, hy⟩).val, (φ₁.symm ⟨y, hy⟩).property, ?_⟩
            simp [f, (φ₁.symm ⟨y, hy⟩).property]
        rwa [himg]
  refine ⟨hzero, fun β c hc htend ↦ ?_⟩
  have htend0 : Filter.Tendsto
      (fun n : ℕ ↦ (turanNumber 2 ℱ n : ℝ) / (n : ℝ) ^ (1 + β))
      Filter.atTop (nhds 0) := by
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop (max F.1 2)] with n hn
    rw [hzero n hn, Nat.cast_zero, zero_div]
  have hceq : c = 0 := tendsto_nhds_unique htend htend0
  linarith

end DegenerateFamilies

/-! ### 2. Inductive Factorial and Semibipartite Zarankiewicz Bounds -/

section SemibipartiteZarankiewicz

private lemma sub_pow_le_descFactorial (d m : ℕ) :
    (d - m) ^ (m + 1) ≤ d.descFactorial (m + 1) := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (d - (j + 1)) ?_
    exact (Nat.pow_le_pow_left (by omega : d - (j + 1) ≤ d - j) (j + 1)).trans ih

private lemma sub_pow_le_factorial_mul_choose (d : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (d - (q - 1)) ^ q ≤ q.factorial * d.choose q := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  simpa using sub_pow_le_descFactorial d m

private lemma factorial_mul_choose_le_pow (n k : ℕ) :
    (k.factorial : ℝ) * (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
  have hnat : k.factorial * n.choose k ≤ n ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  exact_mod_cast hnat

private lemma choose_le_pow_div_factorial (n k : ℕ) :
    (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [le_div_iff₀ hfac, mul_comm]
  exact factorial_mul_choose_le_pow n k

private lemma pow_sum_le_card_pow_mul_sum_pow {α : Type*} (S : Finset α) (f : α → ℝ) {q : ℕ}
    (hq : 1 ≤ q) (hf : ∀ a ∈ S, 0 ≤ f a) :
    (∑ a ∈ S, f a) ^ q ≤ (#S : ℝ) ^ (q - 1) * ∑ a ∈ S, f a ^ q := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [zero_pow (by omega : q ≠ 0)]
  · have hcard : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hconv := Real.pow_arith_mean_le_arith_mean_pow S (fun _ ↦ (#S : ℝ)⁻¹) f
      (fun _ _ ↦ by positivity)
      (by simp [nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
      (fun a ha ↦ hf a ha) q
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ (#S : ℝ) ^ q)
    have h1 : (#S : ℝ) ^ q * ((#S : ℝ)⁻¹ * ∑ a ∈ S, f a) ^ q = (∑ a ∈ S, f a) ^ q := by
      rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul]
    have hpow : (#S : ℝ) ^ q = (#S : ℝ) ^ (q - 1) * (#S : ℝ) := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega]
      rw [pow_succ]
    have h2 : (#S : ℝ) ^ q * ((#S : ℝ)⁻¹ * ∑ a ∈ S, f a ^ q) =
        (#S : ℝ) ^ (q - 1) * ∑ a ∈ S, f a ^ q := by
      rw [hpow, ← mul_assoc, mul_assoc ((#S : ℝ) ^ (q - 1)), mul_inv_cancel₀ hcard.ne', mul_one]
    linarith

private lemma le_of_pow_le_pow_pos {a b : ℝ} {q : ℕ} (hb : 0 ≤ b) (hq : 1 ≤ q)
    (h : a ^ q ≤ b ^ q) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hpow : b ^ q < a ^ q := pow_lt_pow_left₀ hlt hb (by omega)
  linarith

/-- The common link `k`-uniform hypergraph on `↥W` of a vertex subset `A ⊆ V` inside a
`(k + 1)`-uniform hypergraph `H` on `V`. -/
private def commonLink {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph (k + 1) V) (W A : Finset V) : UniformHypergraph k ↥W where
  edges := ((univ : Finset ↥W).powersetCard k).filter
    fun f ↦ ∀ u ∈ A, insert u (f.image Subtype.val) ∈ H.edges
  edge_card _ hf := (mem_powersetCard.mp (mem_filter.mp hf).1).2

private lemma subtype_image_val_eq_of_subset {V : Type*} [DecidableEq V] {W f : Finset V}
    (hfW : f ⊆ W) : (f.subtype (· ∈ W)).image Subtype.val = f := by
  ext x
  simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfW hx, hx⟩⟩

private lemma card_edges_commonLink_eq {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph (k + 1) V) (W A : Finset V) :
    #(commonLink H W A).edges =
      #((W.powersetCard k).filter fun f ↦ ∀ u ∈ A, insert u f ∈ H.edges) := by
  dsimp only [commonLink]
  refine card_bij' (fun f _ ↦ f.image Subtype.val) (fun g _ ↦ g.subtype (· ∈ W)) ?_ ?_ ?_ ?_
  · intro f hf
    rcases mem_filter.mp hf with ⟨hf_pow, hfA⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, hfA⟩
    · intro x hx
      rcases mem_image.mp hx with ⟨y, _, rfl⟩
      exact y.property
    · rw [card_image_of_injective _ Subtype.val_injective, (mem_powersetCard.mp hf_pow).2]
  · intro g hg
    rcases mem_filter.mp hg with ⟨hg_pow, hgA⟩
    rcases mem_powersetCard.mp hg_pow with ⟨hgW, hgcard⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
    · rw [← card_image_of_injective _ Subtype.val_injective,
        subtype_image_val_eq_of_subset hgW, hgcard]
    · rwa [subtype_image_val_eq_of_subset hgW]
  · intro f _
    ext ⟨x, hxW⟩
    simp [hxW]
  · intro g hg
    exact subtype_image_val_eq_of_subset (mem_powersetCard.mp (mem_filter.mp hg).1).1

private lemma sum_choose_extDeg_eq_sum_commonLink {k q : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph (k + 1) V) (U W : Finset V) :
    ∑ f ∈ W.powersetCard k, (#(U.filter fun u ↦ insert u f ∈ H.edges)).choose q =
      ∑ A ∈ U.powersetCard q, #(commonLink H W A).edges := by
  have hterm : ∀ f ∈ W.powersetCard k,
      (#(U.filter fun u ↦ insert u f ∈ H.edges)).choose q =
        ∑ A ∈ U.powersetCard q, if ∀ u ∈ A, insert u f ∈ H.edges then 1 else 0 := by
    intro f _
    rw [← card_powersetCard, ← sum_filter]
    simp only [sum_const, smul_eq_mul, mul_one]
    congr 1
    ext A
    simp only [mem_powersetCard, mem_filter]
    constructor
    · intro ⟨hsub, hcard⟩
      exact ⟨⟨fun u hu ↦ (mem_filter.mp (hsub hu)).1, hcard⟩,
        fun u hu ↦ (mem_filter.mp (hsub hu)).2⟩
    · intro ⟨⟨hAU, hcard⟩, hall⟩
      exact ⟨fun u hu ↦ mem_filter.mpr ⟨hAU hu, hall u hu⟩, hcard⟩
  rw [sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [card_edges_commonLink_eq, ← sum_filter, sum_const, smul_eq_mul, mul_one]

private lemma not_embeds_commonLink {k : ℕ} {V : Type*} [DecidableEq V]
    {t : Fin (k + 1) → ℕ} (ht : ∀ i, 1 ≤ t i)
    {H : UniformHypergraph (k + 1) V} (hfree : ¬ (completeMultipartite t).Embeds H)
    (W : Finset V) {A : Finset V} (hA : #A = t 0) :
    ¬ (completeMultipartite (Fin.tail t)).Embeds (commonLink H W A) := by
  rw [embeds_completeMultipartite_iff] at hfree ⊢
  rintro ⟨φ, hφ_inj, hφ_edges⟩
  have hnot_mem_A : ∀ p : Σ i : Fin k, Fin (Fin.tail t i), (φ p).val ∉ A := by
    intro p hpA
    let g' : (i : Fin k) → Fin (Fin.tail t i) :=
      fun i ↦ if h : i = p.1 then h ▸ p.2 else ⟨0, by have := ht i.succ; dsimp [Fin.tail]; omega⟩
    have hgp : (⟨p.1, g' p.1⟩ : Σ i : Fin k, Fin (Fin.tail t i)) = p := by
      rcases p with ⟨i₀, j₀⟩
      dsimp only [g']
      simp
    let e₀ : Finset ↥W := univ.image fun i : Fin k ↦ φ ⟨i, g' i⟩
    have he₀ : e₀ ∈ (commonLink H W A).edges := hφ_edges g'
    rcases mem_filter.mp he₀ with ⟨he₀_pow, he₀A⟩
    have hcard_img : #(e₀.image Subtype.val) = k := by
      rw [card_image_of_injective _ Subtype.val_injective, (mem_powersetCard.mp he₀_pow).2]
    have hp_e₀ : φ p ∈ e₀ := by
      rw [← hgp]
      exact mem_image_of_mem (fun i : Fin k ↦ φ ⟨i, g' i⟩) (mem_univ p.1)
    have hp_mem : (φ p).val ∈ e₀.image Subtype.val := mem_image_of_mem Subtype.val hp_e₀
    have hins : insert (φ p).val (e₀.image Subtype.val) ∈ H.edges := he₀A (φ p).val hpA
    have hcard_ins := H.edge_card _ hins
    rw [insert_eq_of_mem hp_mem, hcard_img] at hcard_ins
    omega
  let embA : Fin (t 0) ≃ ↥A := (A.equivFinOfCardEq hA).symm
  let ψ : (Σ i : Fin (k + 1), Fin (t i)) → V :=
    fun p ↦ Fin.cases (motive := fun i ↦ Fin (t i) → V)
      (fun j ↦ (embA j).val) (fun i j ↦ (φ ⟨i, j⟩).val) p.1 p.2
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
    induction i₁ using Fin.cases with
    | zero =>
      induction i₂ using Fin.cases with
      | zero =>
        simp only [ψ, Fin.cases_zero] at hEq
        exact Sigma.ext rfl (heq_of_eq (embA.injective (Subtype.ext hEq)))
      | succ i₂ =>
        simp only [ψ, Fin.cases_zero, Fin.cases_succ] at hEq
        exact False.elim (hnot_mem_A ⟨i₂, j₂⟩ (hEq ▸ (embA j₁).property))
    | succ i₁ =>
      induction i₂ using Fin.cases with
      | zero =>
        simp only [ψ, Fin.cases_zero, Fin.cases_succ] at hEq
        exact False.elim (hnot_mem_A ⟨i₁, j₁⟩ (hEq.symm ▸ (embA j₂).property))
      | succ i₂ =>
        simp only [ψ, Fin.cases_succ] at hEq
        have hp := hφ_inj (Subtype.ext hEq)
        injection hp with hi hj
        subst hi
        exact Sigma.ext rfl hj
  refine hfree ⟨ψ, hψ_inj, fun g ↦ ?_⟩
  let e₀ : Finset ↥W := univ.image fun i : Fin k ↦ φ ⟨i, g i.succ⟩
  have he₀ : e₀ ∈ (commonLink H W A).edges := hφ_edges (fun i ↦ g i.succ)
  have hins : insert (embA (g 0)).val (e₀.image Subtype.val) ∈ H.edges :=
    (mem_filter.mp he₀).2 (embA (g 0)).val (embA (g 0)).property
  have himg_eq : (univ.image fun i : Fin (k + 1) ↦ ψ ⟨i, g i⟩) =
      insert (embA (g 0)).val (e₀.image Subtype.val) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_insert, e₀]
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨φ ⟨j, g j.succ⟩, ⟨j, rfl⟩, rfl⟩
    · rintro (rfl | ⟨_, ⟨j, rfl⟩, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨j.succ, rfl⟩
  rwa [himg_eq]

private lemma sum_extDeg_univ_eq {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (L : UniformHypergraph (k + 1) V) :
    ∑ f ∈ (univ : Finset V).powersetCard k,
      #(univ.filter fun v : V ↦ insert v f ∈ L.edges) = (k + 1) * #L.edges := by
  have hswap : ∑ f ∈ (univ : Finset V).powersetCard k,
      #(univ.filter fun v : V ↦ insert v f ∈ L.edges) =
      ∑ v : V, #(((univ : Finset V).powersetCard k).filter fun f ↦ insert v f ∈ L.edges) := by
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [hswap, ← L.sum_degree_eq_mul_card_edges]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [degree_def]
  refine card_bij' (fun f _ ↦ insert v f) (fun e _ ↦ e.erase v) ?_ ?_ ?_ ?_
  · intro f hf
    exact mem_incEdges_iff.mpr ⟨(mem_filter.mp hf).2, mem_insert_self v f⟩
  · intro e he
    rcases mem_incEdges_iff.mp he with ⟨heL, hve⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
    · rw [card_erase_of_mem hve, L.edge_card e heL]
      omega
    · rwa [insert_erase hve]
  · intro f hf
    rcases mem_filter.mp hf with ⟨hf_pow, hins⟩
    refine erase_insert fun hmem ↦ ?_
    have hcard := L.edge_card _ hins
    rw [insert_eq_of_mem hmem, (mem_powersetCard.mp hf_pow).2] at hcard
    omega
  · intro e he
    exact insert_erase (mem_incEdges_iff.mp he).2

private lemma card_edges_le_of_not_embeds_one {t : Fin 1 → ℕ}
    {V : Type*} [DecidableEq V]
    {L : UniformHypergraph 1 V} (hfree : ¬ (completeMultipartite t).Embeds L) :
    #L.edges ≤ t 0 - 1 := by
  by_contra hgt
  push Not at hgt
  have hle : t 0 ≤ #L.edges := by omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hle
  have hsing : ∀ e ∈ L.edges, ∃ x : V, e = {x} :=
    fun e he ↦ card_eq_one.mp (L.edge_card e he)
  choose v hv using hsing
  let embE : Fin (t 0) ≃ ↥E := (E.equivFinOfCardEq hEcard).symm
  let ψ : (Σ i : Fin 1, Fin (t i)) → V :=
    fun p ↦ Fin.cases (motive := fun i ↦ Fin (t i) → V)
      (fun j ↦ v (embE j).val (hEsub (embE j).property)) (fun i ↦ Fin.elim0 i) p.1 p.2
  rw [embeds_completeMultipartite_iff] at hfree
  refine hfree ⟨ψ, ?_, ?_⟩
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
    induction i₁ using Fin.cases with
    | zero =>
      induction i₂ using Fin.cases with
      | zero =>
        simp only [ψ, Fin.cases_zero] at hEq
        have heEq : (embE j₁).val = (embE j₂).val := by
          rw [hv (embE j₁).val (hEsub (embE j₁).property), hv (embE j₂).val (hEsub
              (embE j₂).property), hEq]
        exact Sigma.ext rfl (heq_of_eq (embE.injective (Subtype.ext heEq)))
      | succ i₂ => exact Fin.elim0 i₂
    | succ i₁ => exact Fin.elim0 i₁
  · intro g
    have himg : (univ.image fun i : Fin 1 ↦ ψ ⟨i, g i⟩) = (embE (g 0)).val := by
      ext x
      rw [hv (embE (g 0)).val (hEsub (embE (g 0)).property)]
      simp only [mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        rfl
      · rintro rfl
        exact ⟨0, rfl⟩
    rw [himg]
    exact hEsub (embE (g 0)).property

private lemma prod_init_succ_eq {k : ℕ} (hk : 1 ≤ k) (t : Fin (k + 1) → ℕ) :
    (∏ i : Fin ((k + 1) - 1), (t ⟨i.val, by omega⟩ : ℝ)) =
      (t 0 : ℝ) * ∏ i : Fin (k - 1), (Fin.tail t ⟨i.val, by omega⟩ : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  change (∏ i : Fin (m + 1), (t ⟨i.val, by omega⟩ : ℝ)) =
    (t 0 : ℝ) * ∏ i : Fin m, (t ⟨i.val + 1, by omega⟩ : ℝ)
  rw [Fin.prod_univ_succ]
  rfl

private lemma card_edges_le_factorial_aux :
    ∀ {k : ℕ}, 1 ≤ k →
      ∀ {t : Fin k → ℕ}, (∀ i, 1 ≤ t i) →
        ∀ {V : Type*} [Fintype V] [DecidableEq V], 1 ≤ Fintype.card V →
          ∀ {L : UniformHypergraph k V}, ¬ (completeMultipartite t).Embeds L →
            (#L.edges : ℝ) ≤
              (((∑ i : Fin k, t i) - k : ℕ) : ℝ) / (k.factorial : ℝ) *
                (Fintype.card V : ℝ) ^
                  ((k : ℝ) - 1 / (∏ i : Fin (k - 1), (t ⟨i.val, by omega⟩ : ℝ))) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro t _ V _ _ _ L hfree
    have h1 := card_edges_le_of_not_embeds_one hfree
    have hprod : (∏ i : Fin (1 - 1), (t ⟨i.val, by omega⟩ : ℝ)) = 1 := by simp
    rw [hprod]
    simp only [Nat.factorial_one, Nat.cast_one, div_one, sub_self, Real.rpow_zero, mul_one,
      Fin.sum_univ_one]
    exact_mod_cast h1
  | succ k hk ih =>
    intro t ht V _ _ hV L hfree
    let n : ℕ := Fintype.card V
    change (#L.edges : ℝ) ≤
      (((∑ i : Fin (k + 1), t i) - (k + 1) : ℕ) : ℝ) / ((k + 1).factorial : ℝ) *
        (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) -
          1 / (∏ i : Fin ((k + 1) - 1), (t ⟨i.val, by omega⟩ : ℝ)))
    by_cases hnk : n < k + 1
    · have hemp : L.edges = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e he
        have h1 := L.edge_card e he
        have h2 : #e ≤ n := card_le_univ e
        omega
      rw [hemp, card_empty, Nat.cast_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · push Not at hnk
      let q : ℕ := t 0
      have hq : 1 ≤ q := ht 0
      let t' : Fin k → ℕ := Fin.tail t
      have ht' : ∀ i, 1 ≤ t' i := fun i ↦ ht i.succ
      let S' : ℕ := (∑ i : Fin k, t' i) - k
      let P' : ℝ := ∏ i : Fin (k - 1), (t' ⟨i.val, by omega⟩ : ℝ)
      have hP'1 : 1 ≤ P' := by
        dsimp only [P']
        rw [← Nat.cast_prod]
        exact Nat.one_le_cast.mpr (Finset.one_le_prod fun i _ ↦ ht' ⟨i.val, by omega⟩)
      let P : ℝ := ∏ i : Fin ((k + 1) - 1), (t ⟨i.val, by omega⟩ : ℝ)
      have hP_eq : P = (q : ℝ) * P' := prod_init_succ_eq hk t
      have hP1 : 1 ≤ P := by
        dsimp only [P]
        rw [← Nat.cast_prod]
        exact Nat.one_le_cast.mpr (Finset.one_le_prod fun i _ ↦ ht ⟨i.val, by omega⟩)
      let Fset : Finset (Finset V) := (univ : Finset V).powersetCard k
      have hFcard : #Fset = n.choose k := by simp [Fset, n]
      let deg : Finset V → ℕ := fun f ↦ #(univ.filter fun v : V ↦ insert v f ∈ L.edges)
      let deg' : Finset V → ℕ := fun f ↦ deg f - (q - 1)
      have hsum_deg : (k + 1 : ℝ) * (#L.edges : ℝ) ≤
          (∑ f ∈ Fset, (deg' f : ℝ)) + ((q - 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
        have hnat : (k + 1) * #L.edges ≤ (∑ f ∈ Fset, deg' f) + (q - 1) * n.choose k := by
          calc (k + 1) * #L.edges
              = ∑ f ∈ Fset, deg f := (sum_extDeg_univ_eq L).symm
            _ ≤ ∑ f ∈ Fset, (deg' f + (q - 1)) := sum_le_sum fun f _ ↦ by dsimp [deg']; omega
            _ = (∑ f ∈ Fset, deg' f) + (q - 1) * n.choose k := by
                rw [sum_add_distrib, sum_const, hFcard, smul_eq_mul, mul_comm]
        exact_mod_cast hnat
      have hlink_le : ∀ A ∈ (univ : Finset V).powersetCard q,
          (#(commonLink L univ A).edges : ℝ) ≤
            (S' : ℝ) / (k.factorial : ℝ) * (n : ℝ) ^ ((k : ℝ) - 1 / P') := by
        intro A hA
        have hAcard : #A = t 0 := (mem_powersetCard.mp hA).2
        have hcard_univ : Fintype.card ↥(univ : Finset V) = n := by simp [n]
        have h1 := ih ht' (by rw [hcard_univ]; omega) (not_embeds_commonLink ht hfree univ hAcard)
        simpa only [hcard_univ] using h1
      have hsum_pow : ∑ f ∈ Fset, (deg' f : ℝ) ^ q ≤
          (S' : ℝ) / (k.factorial : ℝ) * (n : ℝ) ^ ((q : ℝ) + ((k : ℝ) - 1 / P')) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        calc ∑ f ∈ Fset, (deg' f : ℝ) ^ q
            ≤ ∑ f ∈ Fset, (q.factorial : ℝ) * ((deg f).choose q : ℝ) :=
              sum_le_sum fun f _ ↦ by exact_mod_cast sub_pow_le_factorial_mul_choose (deg f) hq
          _ = (q.factorial : ℝ) * ∑ A ∈ (univ : Finset V).powersetCard q,
                (#(commonLink L univ A).edges : ℝ) := by
              rw [← mul_sum]
              exact_mod_cast congrArg ((q.factorial : ℕ) * ·)
                (sum_choose_extDeg_eq_sum_commonLink L univ univ)
          _ ≤ (q.factorial : ℝ) * ∑ _A ∈ (univ : Finset V).powersetCard q,
                ((S' : ℝ) / (k.factorial : ℝ) * (n : ℝ) ^ ((k : ℝ) - 1 / P')) :=
              mul_le_mul_of_nonneg_left (sum_le_sum hlink_le) (by positivity)
          _ = ((q.factorial : ℝ) * (n.choose q : ℝ)) *
                ((S' : ℝ) / (k.factorial : ℝ) * (n : ℝ) ^ ((k : ℝ) - 1 / P')) := by
              rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]; ring
          _ ≤ (n : ℝ) ^ q * ((S' : ℝ) / (k.factorial : ℝ) * (n : ℝ) ^ ((k : ℝ) - 1 / P')) :=
              mul_le_mul_of_nonneg_right (factorial_mul_choose_le_pow n q) (by positivity)
          _ = (S' : ℝ) / (k.factorial : ℝ) * (n : ℝ) ^ ((q : ℝ) + ((k : ℝ) - 1 / P')) := by
              rw [← Real.rpow_natCast (n : ℝ) q, ← mul_assoc,
                mul_comm ((n : ℝ) ^ (q : ℝ)), mul_assoc, ← Real.rpow_add hn_pos]
      have hdeg'_bound : ∑ f ∈ Fset, (deg' f : ℝ) ≤
          (S' : ℝ) / (k.factorial : ℝ) * (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1 / P) := by
        refine le_of_pow_le_pow_pos
          (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hq ?_
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        have hS'_pow : (S' : ℝ) ≤ (S' : ℝ) ^ q := by
          exact_mod_cast Nat.le_self_pow (by omega : q ≠ 0) S'
        have hexp_eq : ((k * (q - 1) : ℕ) : ℝ) + ((q : ℝ) + ((k : ℝ) - 1 / P')) =
            (((k + 1 : ℕ) : ℝ) - 1 / P) * (q : ℝ) := by
          have hq_pos : (q : ℝ) ≠ 0 := by positivity
          have hP'_pos : P' ≠ 0 := by positivity
          rw [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one, Nat.cast_add, Nat.cast_one, hP_eq]
          field_simp [hq_pos, hP'_pos]
          ring
        calc (∑ f ∈ Fset, (deg' f : ℝ)) ^ q
            ≤ (#Fset : ℝ) ^ (q - 1) * ∑ f ∈ Fset, (deg' f : ℝ) ^ q :=
              pow_sum_le_card_pow_mul_sum_pow Fset _ hq fun _ _ ↦ by positivity
          _ ≤ ((n : ℝ) ^ k / (k.factorial : ℝ)) ^ (q - 1) *
                ((S' : ℝ) / (k.factorial : ℝ) * (n : ℝ) ^ ((q : ℝ) + ((k : ℝ) - 1 / P'))) := by
              rw [hFcard]
              exact mul_le_mul (pow_le_pow_left₀ (by positivity)
                (choose_le_pow_div_factorial n k) _) hsum_pow
                (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ = ((S' : ℝ) / (k.factorial : ℝ) ^ q) *
                ((n : ℝ) ^ (k * (q - 1)) * (n : ℝ) ^ ((q : ℝ) + ((k : ℝ) - 1 / P'))) := by
              rw [div_pow, ← pow_mul]
              have hfac_q : (k.factorial : ℝ) ^ q =
                  (k.factorial : ℝ) ^ (q - 1) * (k.factorial : ℝ) := by
                rw [← pow_succ, show q - 1 + 1 = q by omega]
              field_simp [hfac_pos.ne']
              rw [hfac_q]
              ring
          _ ≤ ((S' : ℝ) ^ q / (k.factorial : ℝ) ^ q) *
                (n : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - 1 / P) * (q : ℝ)) := by
              rw [← Real.rpow_natCast (n : ℝ) (k * (q - 1)), ← Real.rpow_add hn_pos, hexp_eq]
              gcongr
          _ = ((S' : ℝ) / (k.factorial : ℝ) * (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1 / P)) ^ q := by
              rw [mul_pow, div_pow, ← Real.rpow_natCast (_ ^ _),
                ← Real.rpow_mul (Nat.cast_nonneg n)]
      have hlin_bound : ((q - 1 : ℕ) : ℝ) * (n.choose k : ℝ) ≤
          ((q - 1 : ℕ) : ℝ) / (k.factorial : ℝ) * (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1 / P) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hV
        have hexp_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 / P := by
          have hinv : 1 / P ≤ 1 := div_le_one_of_le₀ hP1 (by positivity)
          rw [Nat.cast_add, Nat.cast_one]
          linarith
        calc ((q - 1 : ℕ) : ℝ) * (n.choose k : ℝ)
            ≤ ((q - 1 : ℕ) : ℝ) * ((n : ℝ) ^ k / (k.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (choose_le_pow_div_factorial n k) (by positivity)
          _ = ((q - 1 : ℕ) : ℝ) / (k.factorial : ℝ) * (n : ℝ) ^ (k : ℝ) := by
              rw [Real.rpow_natCast]; ring
          _ ≤ ((q - 1 : ℕ) : ℝ) / (k.factorial : ℝ) * (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1 / P) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hexp_le)
                (by positivity)
      have hsum_S : S' + (q - 1) = (∑ i : Fin (k + 1), t i) - (k + 1) := by
        have hge : k ≤ ∑ i : Fin k, t' i := by
          calc k = ∑ _i : Fin k, 1 := by simp
            _ ≤ ∑ i : Fin k, t' i := sum_le_sum fun i _ ↦ ht' i
        rw [Fin.sum_univ_succ]
        dsimp only [S', q, t', Fin.tail] at hge ⊢
        omega
      have hcomb : (k + 1 : ℝ) * (#L.edges : ℝ) ≤
          (((∑ i : Fin (k + 1), t i) - (k + 1) : ℕ) : ℝ) / (k.factorial : ℝ) *
            (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1 / P) := by
        calc (k + 1 : ℝ) * (#L.edges : ℝ)
            ≤ (S' : ℝ) / (k.factorial : ℝ) * (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1 / P) +
                ((q - 1 : ℕ) : ℝ) / (k.factorial : ℝ) * (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1 / P) :=
              hsum_deg.trans (add_le_add hdeg'_bound hlin_bound)
          _ = (((S' + (q - 1) : ℕ) : ℝ) / (k.factorial : ℝ)) *
                (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1 / P) := by
              rw [Nat.cast_add (m := S') (n := q - 1), add_div, add_mul]
          _ = (((∑ i : Fin (k + 1), t i) - (k + 1) : ℕ) : ℝ) / (k.factorial : ℝ) *
                (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1 / P) := by
              rw [hsum_S]
      have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hfac_succ : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [← mul_le_mul_iff_right₀ hk1_pos, hfac_succ]
      refine hcomb.trans_eq ?_
      change (((∑ i : Fin (k + 1), t i) - (k + 1) : ℕ) : ℝ) / (k.factorial : ℝ) *
          (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1 / P) =
        (k + 1 : ℝ) * ((((∑ i : Fin (k + 1), t i) - (k + 1) : ℕ) : ℝ) /
          ((k + 1 : ℝ) * (k.factorial : ℝ)) * (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1 / P))
      rw [← mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ hk1_pos.ne']

/-- **Explicit factorial Zarankiewicz bound for complete multipartite hypergraphs**: for every
`k ≥ 2`, part sizes `t : Fin k → ℕ` with `∀ i, 1 ≤ t i`, and finite vertex type `V` with
`1 ≤ Fintype.card V`, every `k`-uniform hypergraph `L` on `V` not embedding `completeMultipartite t`
satisfies `#L.edges ≤ ((∑ i, t i) - k) / k! * |V| ^ (k - 1 / ∏_{i < k - 1} t_i)`. -/
theorem card_edges_le_factorial_of_not_embeds_completeMultipartite
    {k : ℕ} (hk : 2 ≤ k) {t : Fin k → ℕ} (ht : ∀ i, 1 ≤ t i)
    {V : Type*} [Fintype V] [DecidableEq V] (hV : 1 ≤ Fintype.card V)
    {L : UniformHypergraph k V} (hfree : ¬ (completeMultipartite t).Embeds L) :
    (#L.edges : ℝ) ≤
      (((∑ i : Fin k, t i) - k : ℕ) : ℝ) / (k.factorial : ℝ) *
        (Fintype.card V : ℝ) ^
          ((k : ℝ) - 1 / (∏ i : Fin (k - 1), (t ⟨i.val, by omega⟩ : ℝ))) :=
  card_edges_le_factorial_aux (by omega) ht hV hfree

private lemma sum_extDeg_semibipartite_eq {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {V₁ V₂ : Finset V} {H : UniformHypergraph (k + 1) V}
    (hsb : H.IsSemibipartite V₁ V₂) :
    ∑ f ∈ V₂.powersetCard k, #(V₁.filter fun u ↦ insert u f ∈ H.edges) = #H.edges := by
  rcases isSemibipartite_iff.mp hsb with ⟨hdisj, hcov, hcap⟩
  have hswap : ∑ f ∈ V₂.powersetCard k, #(V₁.filter fun u ↦ insert u f ∈ H.edges) =
      ∑ u ∈ V₁, #((V₂.powersetCard k).filter fun f ↦ insert u f ∈ H.edges) := by
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  have hdeg_u : ∀ u ∈ V₁,
      #((V₂.powersetCard k).filter fun f ↦ insert u f ∈ H.edges) = H.degree u := by
    intro u huV₁
    rw [degree_def]
    refine card_bij' (fun f _ ↦ insert u f) (fun e _ ↦ e.erase u) ?_ ?_ ?_ ?_
    · intro f hf
      exact mem_incEdges_iff.mpr ⟨(mem_filter.mp hf).2, mem_insert_self u f⟩
    · intro e he
      rcases mem_incEdges_iff.mp he with ⟨heH, hue⟩
      rcases card_eq_one.mp (hcap e heH) with ⟨w, hw⟩
      have huw : u = w := mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hue, huV₁⟩)
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        rcases mem_erase.mp hx with ⟨hxu, hxe⟩
        rcases mem_union.mp (hcov ▸ mem_univ x) with hx₁ | hx₂
        · exact False.elim (hxu ((mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hxe, hx₁⟩)).trans huw.symm))
        · exact hx₂
      · rw [card_erase_of_mem hue, H.edge_card e heH]
        omega
      · rwa [insert_erase hue]
    · intro f hf
      have hfV₂ := (mem_powersetCard.mp (mem_filter.mp hf).1).1
      exact erase_insert fun hmem ↦ disjoint_left.mp hdisj huV₁ (hfV₂ hmem)
    · intro e he
      exact insert_erase (mem_incEdges_iff.mp he).2
  rw [hswap, sum_congr rfl hdeg_u]
  calc ∑ u ∈ V₁, H.degree u
      = ∑ u ∈ V₁, ∑ e ∈ H.edges, if u ∈ e then 1 else 0 := by
        refine sum_congr rfl fun u _ ↦ ?_
        rw [degree_def, incEdges_def, card_eq_sum_ones, sum_filter]
    _ = ∑ e ∈ H.edges, ∑ u ∈ V₁, if u ∈ e then 1 else 0 := sum_comm
    _ = ∑ e ∈ H.edges, #(e ∩ V₁) := by
        refine sum_congr rfl fun e _ ↦ ?_
        rw [inter_comm, ← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]
    _ = ∑ _e ∈ H.edges, 1 := sum_congr rfl fun e he ↦ hcap e he
    _ = #H.edges := by rw [card_eq_sum_ones]

/-- **Exact semibipartite Zarankiewicz bound for `K^{(r)}_{s_0, …, s_{r-1}}`**: for `r ≥ 3`,
part sizes `s : Fin r → ℕ` with `∀ i, 1 ≤ s i`, `1 ≤ m`, `1 ≤ n`, and any `r`-uniform hypergraph
`H` on `V` that is semibipartite on `(V₁, V₂)` with `#V₁ = m`, `#V₂ = n`, and does not embed
`completeMultipartite s`, `#H.edges` is bounded above by
`((∑_{i=1}^{r-1} s_i - (r - 1)) ^ (1 / s_0) / (r - 1)) * m * n ^ (r - 1 - 1 / ∏_{i < r - 1} s_i)`
plus `(s_0 - 1) * n.choose (r - 1)`. -/
theorem card_edges_semibipartite_le_of_not_embeds_completeMultipartite
    {r : ℕ} (hr : 3 ≤ r) {s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {V : Type*} [Fintype V] [DecidableEq V] {V₁ V₂ : Finset V}
    {H : UniformHypergraph r V} (hsb : H.IsSemibipartite V₁ V₂)
    (hV₁ : #V₁ = m) (hV₂ : #V₂ = n)
    (hfree : ¬ (completeMultipartite s).Embeds H) :
    (#H.edges : ℝ) ≤
      (((∑ i : Fin (r - 1), s ⟨i.val + 1, by omega⟩) - (r - 1) : ℕ) : ℝ) ^
          ((1 : ℝ) / (s ⟨0, by omega⟩ : ℝ)) / ((r - 1 : ℕ) : ℝ) *
        (m : ℝ) *
        (n : ℝ) ^ ((r - 1 : ℝ) - 1 / (∏ i : Fin (r - 1), (s ⟨i.val, by omega⟩ : ℝ))) +
      ((s ⟨0, by omega⟩ - 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hk : 2 ≤ k := by omega
  let q : ℕ := s 0
  have hq : 1 ≤ q := hs 0
  let s' : Fin k → ℕ := Fin.tail s
  have hs' : ∀ i, 1 ≤ s' i := fun i ↦ hs i.succ
  let S' : ℕ := (∑ i : Fin k, s' i) - k
  let P' : ℝ := ∏ i : Fin (k - 1), (s' ⟨i.val, by omega⟩ : ℝ)
  have hP'1 : 1 ≤ P' := by
    dsimp only [P']
    rw [← Nat.cast_prod]
    exact Nat.one_le_cast.mpr (Finset.one_le_prod fun i _ ↦ hs' ⟨i.val, by omega⟩)
  let P : ℝ := ∏ i : Fin ((k + 1) - 1), (s ⟨i.val, by omega⟩ : ℝ)
  have hP_eq : P = (q : ℝ) * P' := prod_init_succ_eq (by omega) s
  have hS'_eq : ((∑ i : Fin ((k + 1) - 1), s ⟨i.val + 1, by omega⟩) - ((k + 1) - 1) : ℕ) = S' := rfl
  have hk_sub_cast : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
  change (#H.edges : ℝ) ≤
    (S' : ℝ) ^ ((1 : ℝ) / (q : ℝ)) / (k : ℝ) * (m : ℝ) *
      (n : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - 1) - 1 / P) +
    ((q - 1 : ℕ) : ℝ) * (n.choose k : ℝ)
  rw [hk_sub_cast]
  let Fset : Finset (Finset V) := V₂.powersetCard k
  have hFcard : #Fset = n.choose k := by rw [card_powersetCard, hV₂]
  let deg : Finset V → ℕ := fun f ↦ #(V₁.filter fun u ↦ insert u f ∈ H.edges)
  let deg' : Finset V → ℕ := fun f ↦ deg f - (q - 1)
  have hsum_deg : (#H.edges : ℝ) ≤
      (∑ f ∈ Fset, (deg' f : ℝ)) + ((q - 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
    have hnat : #H.edges ≤ (∑ f ∈ Fset, deg' f) + (q - 1) * n.choose k := by
      calc #H.edges
          = ∑ f ∈ Fset, deg f := (sum_extDeg_semibipartite_eq hsb).symm
        _ ≤ ∑ f ∈ Fset, (deg' f + (q - 1)) := sum_le_sum fun f _ ↦ by dsimp [deg']; omega
        _ = (∑ f ∈ Fset, deg' f) + (q - 1) * n.choose k := by
            rw [sum_add_distrib, sum_const, hFcard, smul_eq_mul, mul_comm]
    exact_mod_cast hnat
  have hlink_le : ∀ A ∈ V₁.powersetCard q,
      (#(commonLink H V₂ A).edges : ℝ) ≤
        (S' : ℝ) / (k.factorial : ℝ) * (n : ℝ) ^ ((k : ℝ) - 1 / P') := by
    intro A hA
    have hAcard : #A = s 0 := (mem_powersetCard.mp hA).2
    have hcard_V₂ : Fintype.card ↥V₂ = n := by rw [Fintype.card_coe, hV₂]
    have h1 := card_edges_le_factorial_of_not_embeds_completeMultipartite hk hs'
      (by rw [hcard_V₂]; exact hn) (not_embeds_commonLink hs hfree V₂ hAcard)
    simpa only [hcard_V₂] using h1
  have hsum_pow : ∑ f ∈ Fset, (deg' f : ℝ) ^ q ≤
      (S' : ℝ) / (k.factorial : ℝ) * (m : ℝ) ^ q * (n : ℝ) ^ ((k : ℝ) - 1 / P') := by
    calc ∑ f ∈ Fset, (deg' f : ℝ) ^ q
        ≤ ∑ f ∈ Fset, (q.factorial : ℝ) * ((deg f).choose q : ℝ) :=
          sum_le_sum fun f _ ↦ by exact_mod_cast sub_pow_le_factorial_mul_choose (deg f) hq
      _ = (q.factorial : ℝ) * ∑ A ∈ V₁.powersetCard q, (#(commonLink H V₂ A).edges : ℝ) := by
          rw [← mul_sum]
          exact_mod_cast congrArg ((q.factorial : ℕ) * ·)
            (sum_choose_extDeg_eq_sum_commonLink H V₁ V₂)
      _ ≤ (q.factorial : ℝ) * ∑ _A ∈ V₁.powersetCard q,
            ((S' : ℝ) / (k.factorial : ℝ) * (n : ℝ) ^ ((k : ℝ) - 1 / P')) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hlink_le) (by positivity)
      _ = ((q.factorial : ℝ) * (m.choose q : ℝ)) *
            ((S' : ℝ) / (k.factorial : ℝ) * (n : ℝ) ^ ((k : ℝ) - 1 / P')) := by
          rw [sum_const, card_powersetCard, hV₁, nsmul_eq_mul]; ring
      _ ≤ (m : ℝ) ^ q * ((S' : ℝ) / (k.factorial : ℝ) * (n : ℝ) ^ ((k : ℝ) - 1 / P')) :=
          mul_le_mul_of_nonneg_right (factorial_mul_choose_le_pow m q) (by positivity)
      _ = (S' : ℝ) / (k.factorial : ℝ) * (m : ℝ) ^ q * (n : ℝ) ^ ((k : ℝ) - 1 / P') := by ring
  have hdeg'_bound : ∑ f ∈ Fset, (deg' f : ℝ) ≤
      (S' : ℝ) ^ ((1 : ℝ) / (q : ℝ)) / (k : ℝ) * (m : ℝ) * (n : ℝ) ^ ((k : ℝ) - 1 / P) := by
    refine le_of_pow_le_pow_pos
      (mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
        (by positivity)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hq ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hk_le_fac : (k : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial k
    have hexp_eq : ((k * (q - 1) : ℕ) : ℝ) + ((k : ℝ) - 1 / P') =
        ((k : ℝ) - 1 / P) * (q : ℝ) := by
      have hP'_pos : P' ≠ 0 := by positivity
      rw [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one, hP_eq]
      field_simp [hq_pos.ne', hP'_pos]
      ring
    have hS'_rpow : ((S' : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ^ q = (S' : ℝ) := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (Nat.cast_nonneg S'),
        one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    calc (∑ f ∈ Fset, (deg' f : ℝ)) ^ q
        ≤ (#Fset : ℝ) ^ (q - 1) * ∑ f ∈ Fset, (deg' f : ℝ) ^ q :=
          pow_sum_le_card_pow_mul_sum_pow Fset _ hq fun _ _ ↦ by positivity
      _ ≤ ((n : ℝ) ^ k / (k.factorial : ℝ)) ^ (q - 1) *
            ((S' : ℝ) / (k.factorial : ℝ) * (m : ℝ) ^ q * (n : ℝ) ^ ((k : ℝ) - 1 / P')) := by
          rw [hFcard]
          exact mul_le_mul (pow_le_pow_left₀ (by positivity)
            (choose_le_pow_div_factorial n k) _) hsum_pow
            (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = ((S' : ℝ) / (k.factorial : ℝ) ^ q) * (m : ℝ) ^ q *
            ((n : ℝ) ^ (k * (q - 1)) * (n : ℝ) ^ ((k : ℝ) - 1 / P')) := by
          rw [div_pow, ← pow_mul]
          have hfac_q : (k.factorial : ℝ) ^ q =
              (k.factorial : ℝ) ^ (q - 1) * (k.factorial : ℝ) := by
            rw [← pow_succ, show q - 1 + 1 = q by omega]
          field_simp [hfac_pos.ne']
          rw [hfac_q]
          ring
      _ ≤ ((S' : ℝ) / (k : ℝ) ^ q) * (m : ℝ) ^ q *
            (n : ℝ) ^ (((k : ℝ) - 1 / P) * (q : ℝ)) := by
          rw [← Real.rpow_natCast (n : ℝ) (k * (q - 1)), ← Real.rpow_add hn_pos, hexp_eq]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ hk_pos.le hk_le_fac q)
      _ = ((S' : ℝ) ^ ((1 : ℝ) / (q : ℝ)) / (k : ℝ) * (m : ℝ) *
            (n : ℝ) ^ ((k : ℝ) - 1 / P)) ^ q := by
          rw [mul_pow, mul_pow, div_pow, hS'_rpow, ← Real.rpow_natCast (_ ^ _),
            ← Real.rpow_mul (Nat.cast_nonneg n)]
  linarith

/-- **Semibipartite Turán number bound for `K^{(r)}_{s_0, …, s_{r-1}}`**: for `r ≥ 3`,
part sizes `s : Fin r → ℕ` with `∀ i, 1 ≤ s i`, `1 ≤ m`, and `1 ≤ n`, the semibipartite Turán
number `semibipartiteTuranNumber r m n (singletonFamily (completeMultipartite s))` does not exceed
`((∑_{i=1}^{r-1} s_i - (r - 1)) ^ (1 / s_0) / (r - 1)) * m * n ^ (r - 1 - 1 / ∏_{i < r - 1} s_i)`
plus `(s_0 - 1) * n.choose (r - 1)`. -/
theorem semibipartiteTuranNumber_completeMultipartite_le
    {r : ℕ} (hr : 3 ≤ r) {s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (semibipartiteTuranNumber r m n (singletonFamily (completeMultipartite s)) : ℝ) ≤
      (((∑ i : Fin (r - 1), s ⟨i.val + 1, by omega⟩) - (r - 1) : ℕ) : ℝ) ^
          ((1 : ℝ) / (s ⟨0, by omega⟩ : ℝ)) / ((r - 1 : ℕ) : ℝ) *
        (m : ℝ) *
        (n : ℝ) ^ ((r - 1 : ℝ) - 1 / (∏ i : Fin (r - 1), (s ⟨i.val, by omega⟩ : ℝ))) +
      ((s ⟨0, by omega⟩ - 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ) := by
  have : Finite (UniformHypergraph r (Fin m ⊕ Fin n)) :=
    Finite.of_injective (fun H : UniformHypergraph r (Fin m ⊕ Fin n) ↦ H.edges)
      fun H₁ H₂ h ↦ UniformHypergraph.ext h
  let S_adm := {H : UniformHypergraph r (Fin m ⊕ Fin n) |
    H.IsSemibipartite (univ.image Sum.inl) (univ.image Sum.inr) ∧
      H.IsFree (singletonFamily (completeMultipartite s))}
  have hempty_adm : empty r (Fin m ⊕ Fin n) ∈ S_adm := by
    refine ⟨isSemibipartite_inl_inr_iff.mpr (by simp [edges_empty]),
      isFree_singletonFamily_iff.mpr ?_⟩
    rw [embeds_completeMultipartite_iff]
    rintro ⟨f, _, hf⟩
    have h0 := hf fun i ↦ ⟨0, hs i⟩
    simp [edges_empty] at h0
  have hne : ((fun H : UniformHypergraph r (Fin m ⊕ Fin n) ↦ #H.edges) '' S_adm).Nonempty :=
    ⟨#(empty r (Fin m ⊕ Fin n)).edges, empty r (Fin m ⊕ Fin n), hempty_adm, rfl⟩
  have hbdd : BddAbove ((fun H : UniformHypergraph r (Fin m ⊕ Fin n) ↦ #H.edges) '' S_adm) :=
    (Set.toFinite _).bddAbove
  rcases Nat.sSup_mem hne hbdd with ⟨H, ⟨hsb, hfree⟩, hEq⟩
  rw [semibipartiteTuranNumber_def, ← hEq]
  have hcard₁ : #(univ.image (Sum.inl : Fin m → Fin m ⊕ Fin n)) = m := by
    rw [card_image_of_injective _ Sum.inl_injective, card_fin]
  have hcard₂ : #(univ.image (Sum.inr : Fin n → Fin m ⊕ Fin n)) = n := by
    rw [card_image_of_injective _ Sum.inr_injective, card_fin]
  exact card_edges_semibipartite_le_of_not_embeds_completeMultipartite hr hs hm hn hsb
    hcard₁ hcard₂ (isFree_singletonFamily_iff.mp hfree)

/-- **Exact zero base case at `K^{(r)}_{1, …, 1}`**: for `r ≥ 3`, `1 ≤ m`, and `1 ≤ n`, forbidding
the single-edge complete `r`-partite hypergraph forces the semibipartite Turán number to vanish,
matching `semibipartiteTuranNumber_completeMultipartite_le` with equality. -/
theorem semibipartiteTuranNumber_ones_eq_zero {r m n : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    semibipartiteTuranNumber r m n
      (singletonFamily (completeMultipartite (fun _ : Fin r ↦ 1))) = 0 := by
  have hle := semibipartiteTuranNumber_completeMultipartite_le hr (fun _ ↦ le_rfl) hm hn
  have hsum0 : ((∑ _i : Fin (r - 1), (1 : ℕ)) - (r - 1) : ℕ) = 0 := by simp
  rw [hsum0] at hle
  simp only [Nat.cast_zero, Nat.cast_one, div_one, Real.rpow_one, zero_div, zero_mul,
    Nat.sub_self, add_zero] at hle
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle)

/-- **Star-center lower bound for balanced `K^{(r)}_{t, …, t}`**: for `1 ≤ r`, `1 ≤ t`, and
`t - 1 ≤ m`, the semibipartite Turán number of `completeMultipartite (fun _ : Fin r ↦ t)` on
`Fin m ⊕ Fin n` is at least `(t - 1) * n.choose (r - 1)`, showing that the additive term
`(s_0 - 1) * n.choose (r - 1)` in `semibipartiteTuranNumber_completeMultipartite_le` is tight. -/
theorem mul_choose_le_semibipartiteTuranNumber {r m n t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t)
    (htm : t - 1 ≤ m) :
    (t - 1) * n.choose (r - 1) ≤
      semibipartiteTuranNumber r m n
        (singletonFamily (completeMultipartite (fun _ : Fin r ↦ t))) := by
  let C₀ : Finset (Fin m ⊕ Fin n) :=
    (univ.filter fun u : Fin m ↦ u.val < t - 1).image Sum.inl
  let R : Finset (Fin m ⊕ Fin n) := univ.image Sum.inr
  have hC₀_card : #C₀ = t - 1 := by
    rw [card_image_of_injective _ Sum.inl_injective]
    have hbij : #(univ.filter fun u : Fin m ↦ u.val < t - 1) = #(univ : Finset (Fin (t - 1))) := by
      refine card_bij (fun u hu ↦ (⟨u.val, (mem_filter.mp hu).2⟩ : Fin (t - 1)))
        (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) fun i _ ↦ ?_
      exact ⟨⟨i.val, i.isLt.trans_le htm⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩
    rw [hbij, card_fin]
  have hR_card : #R = n := by rw [card_image_of_injective _ Sum.inr_injective, card_fin]
  let H₀ : UniformHypergraph r (Fin m ⊕ Fin n) :=
    { edges := (C₀ ×ˢ R.powersetCard (r - 1)).image fun p ↦ insert p.1 p.2
      edge_card := fun _ he ↦ by
        rcases mem_image.mp he with ⟨⟨u, f⟩, hmem, rfl⟩
        rcases mem_product.mp hmem with ⟨huC, hfR⟩
        rcases mem_powersetCard.mp hfR with ⟨hf_sub, hf_card⟩
        have hnot : u ∉ f := fun huf ↦ by
          rcases mem_image.mp huC with ⟨_, _, rfl⟩
          rcases mem_image.mp (hf_sub huf) with ⟨_, _, hb⟩
          cases hb
        rw [card_insert_of_notMem hnot, hf_card]
        omega }
  have hinter_inl : ∀ u ∈ C₀, ∀ f ∈ R.powersetCard (r - 1),
      insert u f ∩ univ.image Sum.inl = {u} := by
    intro u huC f hfR
    have hf_sub := (mem_powersetCard.mp hfR).1
    rcases mem_image.mp huC with ⟨a₀, _, rfl⟩
    ext x
    simp only [mem_inter, mem_insert, mem_singleton, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨rfl | hxf, ⟨a, hx⟩⟩
      · rfl
      · rcases mem_image.mp (hf_sub hxf) with ⟨b, _, hb⟩
        cases hb.trans hx.symm
    · rintro rfl
      exact ⟨Or.inl rfl, ⟨a₀, rfl⟩⟩
  have hH₀_sb : H₀.IsSemibipartite (univ.image Sum.inl) R := by
    refine isSemibipartite_inl_inr_iff.mpr fun e he ↦ ?_
    rcases mem_image.mp he with ⟨⟨u, f⟩, hmem, rfl⟩
    rcases mem_product.mp hmem with ⟨huC, hfR⟩
    rw [hinter_inl u huC f hfR, card_singleton]
  have hH₀_free : H₀.IsFree (singletonFamily (completeMultipartite (fun _ : Fin r ↦ t))) := by
    rw [isFree_singletonFamily_iff, embeds_completeMultipartite_iff]
    rintro ⟨f, hf_inj, hf_edges⟩
    have hex_center : ∀ j : Fin t, ∃ i : Fin r, f ⟨i, j⟩ ∈ C₀ := by
      intro j
      have he := hf_edges (fun _ ↦ j)
      rcases mem_image.mp he with ⟨⟨u, g⟩, hmem, hEq⟩
      have huC : u ∈ C₀ := (mem_product.mp hmem).1
      have hu_img : u ∈ (univ.image fun i : Fin r ↦ f ⟨i, j⟩) := hEq ▸ mem_insert_self u g
      rcases mem_image.mp hu_img with ⟨i, _, hi⟩
      exact ⟨i, hi ▸ huC⟩
    choose idx hidx using hex_center
    let toCenter : Fin t → ↥C₀ := fun j ↦ ⟨f ⟨idx j, j⟩, hidx j⟩
    have hto_inj : Function.Injective toCenter := by
      intro j₁ j₂ hEq
      have hp := hf_inj (congrArg Subtype.val hEq)
      exact eq_of_heq (Sigma.mk.inj_iff.mp hp).2
    have hle_card : Fintype.card (Fin t) ≤ Fintype.card ↥C₀ :=
      Fintype.card_le_of_injective toCenter hto_inj
    rw [Fintype.card_fin, Fintype.card_coe, hC₀_card] at hle_card
    omega
  have hH₀_card : #H₀.edges = (t - 1) * n.choose (r - 1) := by
    dsimp only [H₀]
    rw [card_image_of_injOn]
    · rw [card_product, hC₀_card, card_powersetCard, hR_card]
    · rintro ⟨u₁, f₁⟩ h₁ ⟨u₂, f₂⟩ h₂ hEq
      dsimp only at hEq
      rcases mem_product.mp h₁ with ⟨hu₁, hf₁⟩
      rcases mem_product.mp h₂ with ⟨hu₂, hf₂⟩
      have huEq : u₁ = u₂ := by
        have hcap := congrArg (· ∩ univ.image Sum.inl) hEq
        rw [hinter_inl u₁ hu₁ f₁ hf₁, hinter_inl u₂ hu₂ f₂ hf₂] at hcap
        exact singleton_injective hcap
      subst huEq
      have hnot₁ : u₁ ∉ f₁ := fun huf ↦ by
        rcases mem_image.mp hu₁ with ⟨_, _, rfl⟩
        rcases mem_image.mp ((mem_powersetCard.mp hf₁).1 huf) with ⟨_, _, hb⟩
        cases hb
      have hnot₂ : u₁ ∉ f₂ := fun huf ↦ by
        rcases mem_image.mp hu₁ with ⟨_, _, rfl⟩
        rcases mem_image.mp ((mem_powersetCard.mp hf₂).1 huf) with ⟨_, _, hb⟩
        cases hb
      have hfEq : f₁ = f₂ := by
        rw [← erase_insert hnot₁, ← erase_insert hnot₂, hEq]
      exact Prod.ext rfl hfEq
  exact hH₀_card ▸ card_edges_le_semibipartiteTuranNumber hH₀_sb hH₀_free

end SemibipartiteZarankiewicz

end TauCeti.UniformHypergraph
