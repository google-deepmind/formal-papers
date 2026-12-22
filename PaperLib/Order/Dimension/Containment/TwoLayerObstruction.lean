module

public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
public import PaperLib.Order.Dimension.Containment.Defs

import PaperLib.Order.Dimension.Containment.DualCertificate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Two-Layer Sphere Containment Obstruction

This module proves unconditionally under standard Lean axioms that no closed-ball inclusion
representation of a sufficiently large two-layer product grid `Fin M × Fin M × Fin 2` in `ℝ^k`
(`k ≥ 1`) can have lexicographically ordered radii with upper-to-lower layer separation ratio at
least `10^6`. Using two-uniform two-color hypergraph Ramsey theory, the second-coordinate radii
along the upper layer yield either a flat 4-tuple or an exponentially growing chain of length
`20000000`, both of which violate the perturbed 10-point dual certificate in
`PaperLib.Order.Dimension.Containment.DualCertificate`.

## Main definitions

- `PaperLib.Order.IsLexRadTwo`: lexicographic radius ordering predicate on
  `Fin M × Fin M × Fin 2`.

## Main results

- `PaperLib.Order.not_sphereRep_of_lex_separated`: impossibility of a positive-radius closed-ball
  inclusion representation of `Fin M × Fin M × Fin 2` satisfying `PaperLib.Order.IsLexRadTwo` and a
  `10⁻⁶` lower-to-upper radius ratio bound whenever `3 ≤ M` and `Nj ≤ M` admits a `60000001`-sized
  monochromatic subset under 2-coloring of pairs.

## References

* S. Felsner, P. C. Fishburn, and W. T. Trotter, *Finite three dimensional partial orders which are
  not sphere orders*, Discrete Mathematics 201 (1999), no. 1–3, 101–132,
  doi:10.1016/S0012-365X(98)00314-8.
* Kira Adaricheva, Arav Agarwal, Na'ama Nevo, *Representation of convex geometries of convex
  dimension 3 by spheres*, arXiv:2308.07384 (2023) (source licensed under CC BY 4.0).
-/

public section

open Metric Order

namespace PaperLib.Order

private lemma pair_orderEmb_zero_one {M : ℕ} {x y : Fin M} (hxy : x < y) :
    ({x, y} : Finset (Fin M)).orderEmbOfFin (Finset.card_pair hxy.ne) 0 = x ∧
      ({x, y} : Finset (Fin M)).orderEmbOfFin (Finset.card_pair hxy.ne) 1 = y := by
  let f : Fin 2 ↪o Fin M :=
    { toFun := fun i ↦ if i = 0 then x else y
      inj' := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [hxy.ne, hxy.ne']
      map_rel_iff' := @fun i j ↦ by
        fin_cases i <;> fin_cases j
        · change x ≤ x ↔ (0 : Fin 2) ≤ 0; exact iff_of_true le_rfl le_rfl
        · change x ≤ y ↔ (0 : Fin 2) ≤ 1; exact iff_of_true hxy.le (by decide)
        · change y ≤ x ↔ (1 : Fin 2) ≤ 0; exact iff_of_false hxy.not_ge (by decide)
        · change y ≤ y ↔ (1 : Fin 2) ≤ 1; exact iff_of_true le_rfl le_rfl }
  have hfs : ∀ i : Fin 2, f i ∈ ({x, y} : Finset (Fin M)) := fun i ↦ by
    fin_cases i
    · change x ∈ ({x, y} : Finset (Fin M)); simp
    · change y ∈ ({x, y} : Finset (Fin M)); simp
  have huniq : f = ({x, y} : Finset (Fin M)).orderEmbOfFin (Finset.card_pair hxy.ne) :=
    Finset.orderEmbOfFin_unique' (Finset.card_pair hxy.ne) hfs
  have hf0 : f 0 = x := by change (if (0 : Fin 2) = 0 then x else y) = x; exact ite_eq_left rfl
  have hf1 : f 1 = y := by
    change (if (1 : Fin 2) = 0 then x else y) = y; exact ite_eq_right (by decide)
  constructor
  · exact (congrArg (fun g : Fin 2 ↪o Fin M ↦ g 0) huniq).symm.trans hf0
  · exact (congrArg (fun g : Fin 2 ↪o Fin M ↦ g 1) huniq).symm.trans hf1

private def liftThreeTwoEmb {M : ℕ} (hM3 : 3 ≤ M) (g₂ : Fin 3 ↪o Fin M) :
    Fin 3 × Fin 3 × Fin 2 ↪o Fin M × Fin M × Fin 2 where
  toFun p := (⟨p.1.val, by omega⟩, g₂ p.2.1, p.2.2)
  inj' a b hab := by
    rcases a with ⟨a₁, a₂, a₃⟩; rcases b with ⟨b₁, b₂, b₃⟩
    simp only [Prod.mk.injEq, Fin.ext_iff] at hab
    exact Prod.ext (Fin.ext hab.1)
      (Prod.ext (g₂.injective (Fin.ext hab.2.1)) (Fin.ext hab.2.2))
  map_rel_iff' := @fun a b ↦ by
    rcases a with ⟨a₁, a₂, a₃⟩; rcases b with ⟨b₁, b₂, b₃⟩
    change ((⟨a₁.val, by omega⟩ : Fin M) ≤ ⟨b₁.val, by omega⟩ ∧
        g₂ a₂ ≤ g₂ b₂ ∧ a₃ ≤ b₃) ↔ (a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧ a₃ ≤ b₃)
    exact and_congr (Fin.mk_le_mk.trans Fin.le_def.symm)
      (and_congr g₂.le_iff_le Iff.rfl)

private lemma bernoulli_pow_gap :
    (1000000 : ℝ) < (1 + (1 : ℝ) / 1000000) ^ 20000000 := by
  have h1 : (2 : ℝ) ≤ (1 + (1 : ℝ) / 1000000) ^ 1000000 := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 1000000 by norm_num) 1000000
    have hmul : (1 : ℝ) + (1000000 : ℕ) * (1 / 1000000) = 2 := by norm_num
    exact hmul ▸ hb
  have h2 : (2 : ℝ) ^ 20 ≤ ((1 + (1 : ℝ) / 1000000) ^ 1000000) ^ 20 :=
    pow_le_pow_left₀ (by norm_num) h1 20
  have h20 : (1000000 : ℝ) < (2 : ℝ) ^ 20 := by norm_num
  have hpow : ((1 + (1 : ℝ) / 1000000) ^ 1000000) ^ 20 =
      (1 + (1 : ℝ) / 1000000) ^ 20000000 := by
    rw [← pow_mul, show (1000000 : ℕ) * 20 = 20000000 by norm_num]
  exact (h20.trans_le h2).trans_eq hpow

/-- Lexicographic radius ordering predicate for closed-ball representations on two layers
`Fin M × Fin M × Fin 2`. -/
structure IsLexRadTwo {M : ℕ} (r : Fin M × Fin M × Fin 2 → ℝ) : Prop where
  /-- Strict monotonicity of radii along the product partial order on `Fin M × Fin M × Fin 2`. -/
  mono_poset : ∀ x y : Fin M × Fin M × Fin 2, x < y → r x < r y
  /-- All lower-layer (`b = 0`) radii are strictly smaller than all upper-layer (`b = 1`) radii. -/
  k_lt : ∀ i₁ j₁ i₂ j₂ : Fin M, r (i₁, j₁, 0) < r (i₂, j₂, 1)
  /-- Within each layer `b`, radii increase strictly with the second coordinate `j`. -/
  j_lt : ∀ i₁ i₂ j₁ j₂ : Fin M, ∀ b : Fin 2, j₁ < j₂ → r (i₁, j₁, b) < r (i₂, j₂, b)

private lemma pts10_ne_pivot_triple {p : Pts10} (hp : p ≠ pts10Pivot) :
    (p.fst, p.snd, p.layer) ≠ (2, 0, 1) := fun h ↦ by
  apply hp
  rcases p with ⟨a, b, c, _⟩
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨h1, h2, h3⟩
  exact Pts10.ext h1 h2 h3

private lemma pts10_hi_snd_pos :
    ∀ p : Pts10, p.layer = 1 → p ≠ pts10Pivot → 0 < p.snd := fun p hp1 hp_ne ↦
  (by decide :
    ∀ t ∈ pts10Set, t.2.2 = 1 → t ≠ (2, 0, 1) → 0 < t.2.1)
    _ p.mem hp1 (pts10_ne_pivot_triple hp_ne)

private lemma pts10_hi_cases :
    ∀ p : Pts10, p.layer = 1 → p ≠ pts10Pivot →
      p.snd = 2 ∨ (p.snd = 1 ∧ 0 < p.fst) := fun p hp1 hp_ne ↦
  (by decide :
    ∀ t ∈ pts10Set, t.2.2 = 1 → t ≠ (2, 0, 1) → t.2.1 = 2 ∨ (t.2.1 = 1 ∧ 0 < t.1))
    _ p.mem hp1 (pts10_ne_pivot_triple hp_ne)

private lemma not_sphereRep_of_lex_flat {k M Nj : ℕ} [NeZero M] (hk : 1 ≤ k) (hM3 : 3 ≤ M)
    (hMN : Nj ≤ M) {c : Fin M × Fin M × Fin 2 → EuclideanSpace ℝ (Fin k)}
    {r : Fin M × Fin M × Fin 2 → ℝ} (hrpos : ∀ x, 0 < r x)
    (hrep : IsInclusionRep (fun x ↦ closedBall (c x) (r x))) (hlex : IsLexRadTwo r)
    (hsep : ∀ i₁ j₁ i₂ j₂ : Fin M, r (i₁, j₁, 0) ≤ ((1 : ℝ) / 1000000) * r (i₂, j₂, 1))
    {S : Finset (Fin Nj)} (hScard : S.card = 60000001)
    (hSflat : ∀ j₀ j₁ : Fin Nj, j₀ < j₁ → j₀ ∈ S → j₁ ∈ S →
      r (0, Fin.castLE hMN j₁, 1) ≤ (1 + (1 : ℝ) / 1000000) * r (0, Fin.castLE hMN j₀, 1)) :
    False := by
  let ε : ℝ := (1 : ℝ) / 1000000
  let y : Fin Nj → ℝ := fun j ↦ r (0, Fin.castLE hMN j, 1)
  let emb := S.orderEmbOfFin hScard
  let g₂ : Fin 3 ↪o Fin M :=
    { toFun := fun j ↦ Fin.castLE hMN (emb ⟨j.val, by omega⟩)
      inj' := fun a b hab ↦ by
        have := emb.injective (Fin.castLE_inj.mp hab)
        exact Fin.ext (by simpa using congrArg Fin.val this)
      map_rel_iff' := @fun a b ↦ by
        change (emb ⟨a.val, by omega⟩).val ≤ (emb ⟨b.val, by omega⟩).val ↔ a ≤ b
        rw [← Fin.le_def, emb.le_iff_le]
        exact Fin.mk_le_mk.trans Fin.le_def.symm }
  let j₃ := emb ⟨3, by omega⟩
  have hflat : y j₃ ≤ (1 + ε) * y (emb ⟨0, by omega⟩) := by
    have hlt : emb ⟨0, by omega⟩ < j₃ := emb.strictMono (Fin.lt_def.mpr (by dsimp; omega))
    exact hSflat _ _ hlt (Finset.orderEmbOfFin_mem _ _ _) (Finset.orderEmbOfFin_mem _ _ _)
  let eFull := liftThreeTwoEmb hM3 g₂
  have hePts_apply : ∀ p : Pts10,
      (pts10OrderEmbedding.trans eFull) p = (⟨p.fst.val, by omega⟩, g₂ p.snd, p.layer) :=
    fun _ ↦ rfl
  refine not_inclusionRep_pts10_of_flat hk (fun p ↦ hrpos _)
    (hrep.comp_orderEmbedding (pts10OrderEmbedding.trans eFull)) (ε := ε)
    (by dsimp [ε]; norm_num) (by dsimp [ε]; norm_num) ?_ ?_
  · intro p hp0
    rw [hePts_apply, hePts_apply, hp0, pts10Pivot_layer]
    exact hsep _ _ _ _
  · intro p hp1 hp_ne
    have hU_le : r ((pts10OrderEmbedding.trans eFull) p) ≤ y j₃ := by
      have hlt_j : g₂ p.snd < Fin.castLE hMN j₃ := by
        dsimp only [g₂, j₃]
        exact Fin.lt_def.mpr (Fin.lt_def.mp (emb.strictMono (Fin.lt_def.mpr p.snd.isLt)))
      rw [hePts_apply, hp1]
      exact (hlex.j_lt _ 0 _ _ 1 hlt_j).le
    have hy0_le :
        y (emb ⟨0, by omega⟩) ≤ r ((pts10OrderEmbedding.trans eFull) pts10Pivot) := by
      change r (0, g₂ 0, 1) ≤ r (⟨2, by omega⟩, g₂ 0, 1)
      have h02 : (0 : Fin M) < ⟨2, by omega⟩ :=
        Fin.lt_def.mpr (by rw [Fin.val_zero]; dsimp; omega)
      exact (hlex.mono_poset _ _ (Prod.mk_lt_mk_iff_left.mpr h02)).le
    have hr_piv_le :
        r ((pts10OrderEmbedding.trans eFull) pts10Pivot) ≤
          r ((pts10OrderEmbedding.trans eFull) p) := by
      rw [hePts_apply, hePts_apply, pts10Pivot_snd, pts10Pivot_layer, hp1]
      exact (hlex.j_lt _ _ _ _ 1 (g₂.strictMono (pts10_hi_snd_pos p hp1 hp_ne))).le
    have hrx_pos : 0 < r ((pts10OrderEmbedding.trans eFull) p) := hrpos _
    have hratio_ge :
        1 - ε ≤ r ((pts10OrderEmbedding.trans eFull) pts10Pivot) /
          r ((pts10OrderEmbedding.trans eFull) p) := by
      rw [le_div_iff₀ hrx_pos]
      have h1 :
          r ((pts10OrderEmbedding.trans eFull) p) ≤
            (1 + ε) * r ((pts10OrderEmbedding.trans eFull) pts10Pivot) :=
        hU_le.trans (hflat.trans (mul_le_mul_of_nonneg_left hy0_le (by dsimp [ε]; norm_num)))
      have h2 : (1 - ε) * (1 + ε) ≤ 1 := by dsimp [ε]; norm_num
      have h3 :
          (1 - ε) * r ((pts10OrderEmbedding.trans eFull) p) ≤
            ((1 - ε) * (1 + ε)) * r ((pts10OrderEmbedding.trans eFull) pts10Pivot) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (by dsimp [ε]; norm_num)
      exact h3.trans (mul_le_of_le_one_left (hrpos _).le h2)
    have hratio_le :
        r ((pts10OrderEmbedding.trans eFull) pts10Pivot) /
          r ((pts10OrderEmbedding.trans eFull) p) ≤ 1 :=
      (div_le_one hrx_pos).mpr hr_piv_le
    dsimp only [ε] at hratio_ge
    exact abs_le.mpr ⟨by linarith only [hratio_ge], by linarith only [hratio_le]⟩

/-- **Two-Layer Sphere Containment Obstruction**: no positive-radius closed-ball inclusion
representation of `Fin M × Fin M × Fin 2` in `ℝ^k` (`k ≥ 1`) with lexicographically ordered radii
(`PaperLib.Order.IsLexRadTwo r`) can satisfy `r (i₁, j₁, 0) ≤ 10⁻⁶ * r (i₂, j₂, 1)` across all pairs
when `3 ≤ M`, `Nj ≤ M`, and `Finset.IsHypergraphRamsey₂ 2 (Fin Nj) 60000001 60000001`. -/
theorem not_sphereRep_of_lex_separated {k M Nj : ℕ} (hk : 1 ≤ k) (hM3 : 3 ≤ M)
    (hMN : Nj ≤ M) (hRj : Finset.IsHypergraphRamsey₂ 2 (Fin Nj) 60000001 60000001)
    {c : Fin M × Fin M × Fin 2 → EuclideanSpace ℝ (Fin k)}
    {r : Fin M × Fin M × Fin 2 → ℝ} (hrpos : ∀ x, 0 < r x)
    (hrep : IsInclusionRep (fun x ↦ closedBall (c x) (r x))) (hlex : IsLexRadTwo r)
    (hsep : ∀ i₁ j₁ i₂ j₂ : Fin M, r (i₁, j₁, 0) ≤ ((1 : ℝ) / 1000000) * r (i₂, j₂, 1)) :
    False := by
  have : NeZero M := ⟨by omega⟩
  let ε : ℝ := (1 : ℝ) / 1000000
  let y : Fin Nj → ℝ := fun j ↦ r (0, Fin.castLE hMN j, 1)
  let col : {e : Finset (Fin Nj) // e.card = 2} → Fin 2 := fun e ↦
    let emb := e.val.orderEmbOfFin e.property
    if y (emb 1) ≤ (1 + ε) * y (emb 0) then 0 else 1
  have hy_mono : StrictMono y := fun a b hab ↦
    hlex.j_lt 0 0 (Fin.castLE hMN a) (Fin.castLE hMN b) 1 (Fin.lt_def.mpr (Fin.lt_def.mp hab))
  have hy_pos : ∀ j, 0 < y j := fun j ↦ hrpos _
  rcases Finset.isHypergraphRamsey₂_iff.mp hRj col with ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
  · refine not_sphereRep_of_lex_flat hk hM3 hMN hrpos hrep hlex hsep hScard
      fun j₀ j₁ hlt hj0 hj1 ↦ ?_
    have hcol : col ⟨{j₀, j₁}, Finset.card_pair hlt.ne⟩ = 0 :=
      Finset.isUniformMono_iff.mp hSmono _ (Finset.card_pair hlt.ne)
        (Finset.insert_subset_iff.mpr ⟨hj0, Finset.singleton_subset_iff.mpr hj1⟩)
    have hemb := pair_orderEmb_zero_one hlt
    dsimp only [col] at hcol
    rw [hemb.1, hemb.2] at hcol
    by_contra! hnot
    have hnot' : ¬ y j₁ ≤ (1 + ε) * y j₀ := by
      dsimp only [y, ε]
      linarith only [hnot]
    rw [ite_eq_right hnot'] at hcol
    exact absurd hcol (by decide)
  · let emb := T.orderEmbOfFin hTcard
    let idx : Fin 3 → Fin 60000001
      | 0 => ⟨0, by omega⟩
      | 1 => ⟨20000001, by omega⟩
      | 2 => ⟨40000001, by omega⟩
    have hidx : StrictMono idx := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact Fin.lt_def.mpr (by dsimp [idx]; omega)
    let g₂ : Fin 3 ↪o Fin M := OrderEmbedding.ofStrictMono
      (fun j ↦ Fin.castLE hMN (emb (idx j)))
      (fun a b hab ↦ Fin.lt_def.mpr (Fin.lt_def.mp (emb.strictMono (hidx hab))))
    have hg0 : g₂ 0 = Fin.castLE hMN (emb ⟨0, by omega⟩) := rfl
    have hg1 : g₂ 1 = Fin.castLE hMN (emb ⟨20000001, by omega⟩) := rfl
    have hg2 : g₂ 2 = Fin.castLE hMN (emb ⟨40000001, by omega⟩) := rfl
    have hstep : ∀ (n : ℕ) (hn : n + 1 ≤ 60000000),
        (1 + ε) ^ n * y (emb ⟨1, by omega⟩) ≤ y (emb ⟨n + 1, by omega⟩) := by
      intro n hn
      induction n with
      | zero => simp
      | succ m ih =>
        have hm : m + 1 ≤ 60000000 := by omega
        have hlt : emb ⟨m + 1, by omega⟩ < emb ⟨m + 2, by omega⟩ :=
          emb.strictMono (Fin.lt_def.mpr (by dsimp; omega))
        have hcol : col ⟨{emb ⟨m + 1, by omega⟩, emb ⟨m + 2, by omega⟩},
            Finset.card_pair hlt.ne⟩ = 1 :=
          Finset.isUniformMono_iff.mp hTmono _ (Finset.card_pair hlt.ne)
            (Finset.insert_subset_iff.mpr ⟨Finset.orderEmbOfFin_mem _ _ _,
              Finset.singleton_subset_iff.mpr (Finset.orderEmbOfFin_mem _ _ _)⟩)
        have hemb := pair_orderEmb_zero_one hlt
        dsimp only [col] at hcol
        rw [hemb.1, hemb.2] at hcol
        have hgt : (1 + ε) * y (emb ⟨m + 1, by omega⟩) < y (emb ⟨m + 2, by omega⟩) := by
          by_contra! hle
          rw [ite_eq_left hle] at hcol
          exact absurd hcol (by decide)
        have ih' := ih hm
        rw [pow_succ', mul_assoc]
        have hpos : (0 : ℝ) < 1 + ε := by dsimp [ε]; norm_num
        exact (mul_le_mul_of_nonneg_left ih' hpos.le).trans hgt.le
    have h20M := hstep 20000000 (by omega)
    have hgap : (1000000 : ℝ) * y (emb ⟨1, by omega⟩) < y (emb ⟨20000001, by omega⟩) := by
      have hpow : (1000000 : ℝ) < (1 + ε) ^ 20000000 := bernoulli_pow_gap
      exact (mul_lt_mul_of_pos_right hpow (hy_pos _)).trans_le h20M
    let eFull := liftThreeTwoEmb hM3 g₂
    have hePts_apply : ∀ p : Pts10,
        (pts10OrderEmbedding.trans eFull) p = (⟨p.fst.val, by omega⟩, g₂ p.snd, p.layer) :=
      fun _ ↦ rfl
    refine not_inclusionRep_pts10_of_separated hk (fun p ↦ hrpos _)
      (hrep.comp_orderEmbedding (pts10OrderEmbedding.trans eFull)) (ε := ε)
      (by dsimp [ε]; norm_num) (by dsimp [ε]; norm_num) ?_ ?_
    · intro p hp0
      rw [hePts_apply, hePts_apply, hp0, pts10Pivot_layer]
      exact hsep _ _ _ _
    · intro p hp1 hp_ne
      have hr_piv_lt_y1 :
          r ((pts10OrderEmbedding.trans eFull) pts10Pivot) < y (emb ⟨1, by omega⟩) := by
        rw [hePts_apply, pts10Pivot_snd, pts10Pivot_layer, hg0]
        have h01 : Fin.castLE hMN (emb ⟨0, by omega⟩) < Fin.castLE hMN (emb ⟨1, by omega⟩) :=
          Fin.lt_def.mpr (Fin.lt_def.mp (emb.strictMono (Fin.lt_def.mpr (by dsimp; omega))))
        exact hlex.j_lt _ 0 _ _ 1 h01
      have hy20_le :
          y (emb ⟨20000001, by omega⟩) ≤ r ((pts10OrderEmbedding.trans eFull) p) := by
        rw [hePts_apply, hp1]
        rcases pts10_hi_cases p hp1 hp_ne with hsnd2 | ⟨hsnd1, hfst_pos⟩
        · rw [hsnd2, hg2]
          have h24 : Fin.castLE hMN (emb ⟨20000001, by omega⟩) <
              Fin.castLE hMN (emb ⟨40000001, by omega⟩) :=
            Fin.lt_def.mpr (Fin.lt_def.mp (emb.strictMono (Fin.lt_def.mpr (by dsimp; omega))))
          exact (hlex.j_lt 0 _ _ _ 1 h24).le
        · rw [hsnd1, hg1]
          have h0i : (0 : Fin M) < ⟨p.fst.val, by omega⟩ :=
            Fin.lt_def.mpr (by rw [Fin.val_zero]; exact Fin.lt_def.mp hfst_pos)
          exact (hlex.mono_poset _ _ (Prod.mk_lt_mk_iff_left.mpr h0i)).le
      have hrx_pos : 0 < r ((pts10OrderEmbedding.trans eFull) p) := hrpos _
      rw [div_le_iff₀ hrx_pos]
      have hle1 :
          (1000000 : ℝ) * r ((pts10OrderEmbedding.trans eFull) pts10Pivot) ≤
            r ((pts10OrderEmbedding.trans eFull) p) :=
        (mul_le_mul_of_nonneg_left hr_piv_lt_y1.le (by norm_num)).trans
          (hgap.le.trans hy20_le)
      dsimp only [ε]
      linarith only [hle1]

end PaperLib.Order
