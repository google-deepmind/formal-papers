module

public import PaperLib.Combinatorics.Grid.IntRect
public import PaperLib.SetTheory.Descriptive.SubgroupMarker
public import Mathlib.Topology.LocallyConstant.Basic

import Mathlib.Data.Finset.Sort

/-!
# Subgroup Marker Regions on the Binary Bernoulli Shift

This module generalizes the Gao–Jackson marker regions theorem on $F(2^{\mathbb{Z}^n})$ to
arbitrary injective subgroup actions $\iota : (\mathrm{Fin}\,m \to \mathbb{Z}) \to+
(\mathrm{Fin}\,n \to \mathbb{Z})$:
1. Packing bound on $(\iota, R)$-$\ell_\infty$-separated markers in $F(2^{\mathbb{Z}^n})$ and
   deterministic integer interval avoidance `pickAvoid`.
2. Deterministic 1D cut-point interval splitting (`splitRun`, `splitBlock`, `splitByCuts`) and
   $m$-dimensional subrectangle decomposition (`rectPartitionFrom`) with side cardinalities in
   $\{d, d + 1\}$.
3. Inductive construction of locally constant Voronoi-like $m$-dimensional bounding boxes
   `boxRec` along $\iota$-shifts over a clopen $(\iota, 9 R_{\mathrm{sep}})$-$\ell_\infty$-separated
   partition of a clopen $(\iota, R_{\mathrm{sep}})$-$\ell_\infty$-marker.
4. Locally constant, shift-equivariant subgroup marker region maps (side-cardinality and
   side-length variants), discrete-product clopenness helper, closed and clopen subgroup
   marker-region equivalence relation, linearly independent generating-set specialization, and
   concrete non-vacuity witness for $m = 1, n = 2, \iota(a) = (2a, 0), d = 2$.

## Main declarations

- `Descriptive.exists_clopen_subgroup_rect_region_map`: locally constant, $\iota$-shift-equivariant
  marker region map on $F(2^{\mathbb{Z}^n})$ into `Combinatorics.Grid.GenIntRect m` with side
  cardinalities in $\{d, d + 1\}$ ($d \ge 1$).
- `Descriptive.exists_clopen_subgroup_rect_region_map_sideLen`: side-length variant with side
  lengths in $\{d, d + 1\}$ for all $d : \mathbb{N}$.
- `Descriptive.isClopen_prod_discrete_of_slice_clopen`: product-space clopenness on $X \times Y$
  from clopen slices when $Y$ carries the discrete topology.
- `Descriptive.exists_clopen_subgroup_rect_equivalence_sideLen`: closed, shift-wise and
  discrete-product clopen $\iota$-orbit subequivalence relation whose classes are $m$-dimensional
  generalized rectangles with side lengths in $\{d, d + 1\}$.
- `Descriptive.exists_clopen_linIndep_rect_region_map`: basis extraction and subgroup marker region
  map for any finite symmetric $0$-free linearly independent set $S \subseteq \mathbb{Z}^n$ of
  cardinality $2m$.
- `Descriptive.exists_clopen_subgroup_rect_region_map_witness`: concrete non-vacuity witness for
  $m = 1, n = 2, \iota(a) = (2a, 0), d = 2$.

## References

* Su Gao, Ruijun Wang, Tianhao Wang, *Continuous Edge Chromatic Numbers of Abelian Group
  Actions*, arXiv:2406.02825 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Descriptive

open Set

section PackingAndAvoidance

private abbrev subgroupMarkerSep (m d : ℕ) : ℕ := 2 * (17 ^ m) * (2 * d ^ 2 + 1) + 1

private lemma packing_bound_subgroup {m n Rsep : ℕ} (hR : 1 ≤ Rsep)
    (ι : (Fin m → ℤ) →+ (Fin n → ℤ))
    {M : Set (addFreePart Bool (Fin n → ℤ))} (hsep : IsSubgroupLInfSeparated ι Rsep M)
    (x : addFreePart Bool (Fin n → ℤ))
    [DecidablePred fun g : Fin m → ℤ ↦ freeShift (ι g) x ∈ M] :
    ((supBallFinset m (8 * Rsep)).filter fun g ↦ freeShift (ι g) x ∈ M).card ≤ 17 ^ m := by
  let S := (supBallFinset m (8 * Rsep)).filter fun g ↦ freeShift (ι g) x ∈ M
  let T : Finset (Fin m → ℤ) :=
    Combinatorics.Grid.gridBox m (fun _ ↦ (-8 : ℤ)) (fun _ ↦ (8 : ℤ))
  let q : (Fin m → ℤ) → (Fin m → ℤ) := fun g i ↦ g i / (Rsep : ℤ)
  have hRpos : (0 : ℤ) < (Rsep : ℤ) := by omega
  have hmaps : ∀ g ∈ S, q g ∈ T := fun g hg ↦ by
    have hgn : intVecSupNorm g ≤ 8 * Rsep := mem_supBallFinset_iff.mp (Finset.mem_filter.mp hg).1
    rw [Combinatorics.Grid.mem_gridBox]; intro i
    have hi : (g i).natAbs ≤ 8 * Rsep := (natAbs_le_intVecSupNorm g i).trans hgn
    have hlo : (-8 : ℤ) * (Rsep : ℤ) ≤ g i := by
      have h1 : -((8 * Rsep : ℕ) : ℤ) ≤ g i := by omega
      simpa using h1
    have hhi : g i < (9 : ℤ) * (Rsep : ℤ) := by
      have h1 : g i ≤ ((8 * Rsep : ℕ) : ℤ) := by omega
      push_cast at h1; linarith
    refine ⟨Int.le_ediv_of_mul_le hRpos hlo, ?_⟩
    have hlt : g i / (Rsep : ℤ) < 9 := Int.ediv_lt_of_lt_mul hRpos hhi
    dsimp only [q]; omega
  have hinj : Set.InjOn q (S : Set (Fin m → ℤ)) := fun g₁ hg₁ g₂ hg₂ hq ↦ by
    have hg₁M : freeShift (ι g₁) x ∈ M := (Finset.mem_filter.mp hg₁).2
    have hg₂M : freeShift (ι g₂) x ∈ M := (Finset.mem_filter.mp hg₂).2
    have hnorm : intVecSupNorm (g₁ - g₂) < Rsep := by
      rw [intVecSupNorm_def, Finset.sup_lt_iff (Nat.pos_of_ne_zero (by omega))]
      intro i _
      have hqi : g₁ i / (Rsep : ℤ) = g₂ i / (Rsep : ℤ) := congr_fun hq i
      have h1 := Int.mul_ediv_add_emod (g₁ i) (Rsep : ℤ)
      have h2 := Int.mul_ediv_add_emod (g₂ i) (Rsep : ℤ)
      have hr10 := Int.emod_nonneg (g₁ i) (ne_of_gt hRpos)
      have hr1R := Int.emod_lt_of_pos (g₁ i) hRpos
      have hr20 := Int.emod_nonneg (g₂ i) (ne_of_gt hRpos)
      have hr2R := Int.emod_lt_of_pos (g₂ i) hRpos
      change (g₁ i - g₂ i).natAbs < Rsep; rw [hqi] at h1; omega
    have hshift : freeShift (ι (g₁ - g₂)) (freeShift (ι g₂) x) = freeShift (ι g₁) x := by
      rw [← freeShift_add, ← map_add, sub_add_cancel]
    by_contra hne
    exact isSubgroupLInfSeparated_iff.mp hsep (freeShift (ι g₂) x) hg₂M (g₁ - g₂)
      (sub_ne_zero.mpr hne) hnorm (hshift.symm ▸ hg₁M)
  have hT : T.card = 17 ^ m := by
    dsimp only [T]; rw [Combinatorics.Grid.gridBox_def, Fintype.card_piFinset]
    simp only [Int.card_Icc]; norm_num
  exact (Finset.card_le_card_of_injOn q hmaps hinj).trans_eq hT

private def pickAvoid (a b : ℤ) (D : ℕ) (F : Finset ℤ) : ℤ :=
  let good := (Finset.Icc a b).filter fun z ↦ ∀ c ∈ F, (D : ℤ) ≤ |z - c|
  if h : good.Nonempty then good.min' h else a

private lemma pickAvoid_mem {a b : ℤ} (hab : a ≤ b) (D : ℕ) (F : Finset ℤ) :
    pickAvoid a b D F ∈ Finset.Icc a b := by
  dsimp only [pickAvoid]; split_ifs with hgood
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hgood)).1
  · exact Finset.mem_Icc.mpr ⟨le_rfl, hab⟩

private lemma pickAvoid_spec {a b : ℤ} {D : ℕ} {F : Finset ℤ}
    (hD : 1 ≤ D) (hcard : (2 * D + 1) * F.card < (b - a + 1).toNat) :
    pickAvoid a b D F ∈ Finset.Icc a b ∧ ∀ c ∈ F, (D : ℤ) ≤ |pickAvoid a b D F - c| := by
  let good := (Finset.Icc a b).filter fun z ↦ ∀ c ∈ F, (D : ℤ) ≤ |z - c|
  let bad := F.biUnion fun c ↦ Finset.Icc (c - ((D : ℤ) - 1)) (c + ((D : ℤ) - 1))
  have hbad_card : bad.card ≤ (2 * D + 1) * F.card := by
    calc bad.card
        ≤ ∑ c ∈ F, (Finset.Icc (c - ((D : ℤ) - 1)) (c + ((D : ℤ) - 1))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ F, (2 * D + 1) := Finset.sum_le_sum fun c _ ↦ by rw [Int.card_Icc]; omega
      _ = (2 * D + 1) * F.card := by simp [Nat.mul_comm]
  have hIcc_card : (Finset.Icc a b).card = (b - a + 1).toNat := by rw [Int.card_Icc]; omega
  have hne_sdiff : (Finset.Icc a b \ bad).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    have hle := Finset.card_le_card h; omega
  obtain ⟨z₀, hz₀⟩ := hne_sdiff; rw [Finset.mem_sdiff] at hz₀
  have hne_good : good.Nonempty := ⟨z₀, Finset.mem_filter.mpr ⟨hz₀.1, fun c hcF ↦ by
    have hnot : z₀ ∉ Finset.Icc (c - ((D : ℤ) - 1)) (c + ((D : ℤ) - 1)) :=
      fun hm ↦ hz₀.2 (Finset.mem_biUnion.mpr ⟨c, hcF, hm⟩)
    rw [Finset.mem_Icc] at hnot
    by_cases hle : c ≤ z₀
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_neg (by omega)]; omega⟩⟩
  have hpa : pickAvoid a b D F = good.min' hne_good := by
    dsimp only [pickAvoid]; exact dite_eq_left hne_good
  exact hpa ▸ Finset.mem_filter.mp (Finset.min'_mem good hne_good)

end PackingAndAvoidance

section IntervalAndRectPartition

private def splitRun (start : ℤ) (len : ℕ) : ℕ → List (ℤ × ℤ)
  | 0 => []
  | k + 1 => (start, start + (len : ℤ) - 1) :: splitRun (start + (len : ℤ)) len k

private lemma splitRun_prop {len : ℕ} (hlen : 1 ≤ len) :
    ∀ (k : ℕ) (start : ℤ),
      (∀ p ∈ splitRun start len k, p.1 ≤ p.2 ∧ (p.2 - p.1 + 1).toNat = len ∧
        start ≤ p.1 ∧ p.2 ≤ start + (k : ℤ) * (len : ℤ) - 1) ∧
      ((splitRun start len k).Pairwise fun p q ↦ p.2 < q.1) ∧
      (⋃ p ∈ splitRun start len k, Set.Icc p.1 p.2) =
        Set.Icc start (start + (k : ℤ) * (len : ℤ) - 1) := by
  intro k; induction k with
  | zero => intro start; refine ⟨fun _ hp ↦ by simp [splitRun] at hp, by simp [splitRun], ?_⟩
            ext x; simp [splitRun]
  | succ k ih =>
    intro start; obtain ⟨ihp, ihpw, ihu⟩ := ih (start + (len : ℤ))
    refine ⟨fun p hp ↦ ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨by omega, by omega, le_rfl, ?_⟩; push_cast; nlinarith
      · obtain ⟨h1, h2, h3, h4⟩ := ihp p hp
        refine ⟨h1, h2, by omega, ?_⟩; push_cast at h4 ⊢; linarith
    · rw [splitRun, List.pairwise_cons]
      exact ⟨fun q hq ↦ by obtain ⟨_, _, hlo, _⟩ := ihp q hq; omega, ihpw⟩
    · ext x; simp only [splitRun, List.mem_cons, Set.mem_iUnion, exists_prop, Set.mem_Icc]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨p, rfl | hp, hxp⟩
        · have hle : (len : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * (len : ℤ) := by push_cast; nlinarith
          exact ⟨hxp.1, by omega⟩
        · have hx := Set.mem_Icc.mp (ihu ▸ Set.mem_iUnion₂.mpr ⟨p, hp, hxp⟩)
          push_cast; constructor <;> linarith
      · by_cases hle : x ≤ start + (len : ℤ) - 1
        · exact ⟨(start, start + (len : ℤ) - 1), Or.inl rfl, hx.1, hle⟩
        · have hx' : x ∈ Set.Icc (start + (len : ℤ))
              (start + (len : ℤ) + (k : ℤ) * (len : ℤ) - 1) := by
            rw [Set.mem_Icc]; push_cast at hx; constructor <;> linarith
          obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp (ihu.symm ▸ hx')
          exact ⟨q, Or.inr hq, hxq⟩

private def splitBlock (a : ℤ) (L d : ℕ) : List (ℤ × ℤ) :=
  splitRun a (d + 1) (L % d) ++
    splitRun (a + ((L % d : ℕ) : ℤ) * ((d : ℤ) + 1)) d (L / d - L % d)

private lemma splitBlock_prop {a : ℤ} {L d : ℕ} (hd : 1 ≤ d) (hL : d ^ 2 ≤ L) :
    (∀ p ∈ splitBlock a L d,
      p.1 ≤ p.2 ∧ ((p.2 - p.1 + 1).toNat = d ∨ (p.2 - p.1 + 1).toNat = d + 1) ∧
      a ≤ p.1 ∧ p.2 ≤ a + (L : ℤ) - 1) ∧
    ((splitBlock a L d).Pairwise fun p q ↦ p.2 < q.1) ∧
    (⋃ p ∈ splitBlock a L d, Set.Icc p.1 p.2) = Set.Icc a (a + (L : ℤ) - 1) := by
  have hd0 : 0 < d := by omega
  have hr_le_q : L % d ≤ L / d :=
    (Nat.mod_lt L hd0).le.trans ((Nat.le_div_iff_mul_le hd0).mpr (by simpa [sq] using hL))
  have hlen_eq : (L % d) * (d + 1) + (L / d - L % d) * d = L := by
    have hdiv := Nat.div_add_mod L d; zify [hr_le_q]; nlinarith
  have hlenZ : ((L % d : ℕ) : ℤ) * ((d : ℤ) + 1) +
      ((L / d - L % d : ℕ) : ℤ) * (d : ℤ) = (L : ℤ) := by exact_mod_cast hlen_eq
  have hnn1 : 0 ≤ ((L % d : ℕ) : ℤ) * ((d : ℤ) + 1) := by positivity
  have hnn2 : 0 ≤ ((L / d - L % d : ℕ) : ℤ) * (d : ℤ) := by positivity
  obtain ⟨hp1, hpw1, hu1⟩ := splitRun_prop (by omega : 1 ≤ d + 1) (L % d) a
  obtain ⟨hp2, hpw2, hu2⟩ :=
    splitRun_prop hd (L / d - L % d) (a + ((L % d : ℕ) : ℤ) * ((d : ℤ) + 1))
  refine ⟨fun p hp ↦ ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hp with h1 | h2
    · obtain ⟨a1, a2, a3, a4⟩ := hp1 p h1; push_cast at a4; exact ⟨a1, Or.inr a2, a3, by linarith⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hp2 p h2; exact ⟨a1, Or.inl a2, by linarith, by linarith⟩
  · rw [splitBlock, List.pairwise_append]
    exact ⟨hpw1, hpw2, fun p hp q hq ↦ by
      have ha4 := (hp1 p hp).2.2.2; have hb3 := (hp2 q hq).2.2.1; push_cast at ha4; linarith⟩
  · ext x; simp only [splitBlock, Set.mem_iUnion, List.mem_append, exists_prop]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨p, h1 | h2, hxp⟩
      · have hm := Set.mem_Icc.mp (hu1 ▸ Set.mem_iUnion₂.mpr ⟨p, h1, hxp⟩)
        push_cast at hm; exact Set.mem_Icc.mpr ⟨hm.1, by linarith⟩
      · have hm := Set.mem_Icc.mp (hu2 ▸ Set.mem_iUnion₂.mpr ⟨p, h2, hxp⟩)
        exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
    · rw [Set.mem_Icc] at hx
      by_cases hlt : x ≤ a + ((L % d : ℕ) : ℤ) * ((d : ℤ) + 1) - 1
      · obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp
          (hu1.symm ▸ Set.mem_Icc.mpr ⟨hx.1, by push_cast; linarith⟩)
        exact ⟨p, Or.inl hp, hxp⟩
      · obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp
          (hu2.symm ▸ Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)
        exact ⟨p, Or.inr hp, hxp⟩

private def splitByCuts (d : ℕ) : List ℤ → List (ℤ × ℤ)
  | [] => []
  | [_] => []
  | a :: b :: rest => splitBlock a (b - a).toNat d ++ splitByCuts d (b :: rest)

private lemma isChain_le_mem (r : ℤ) :
    ∀ l : List ℤ, (r :: l).IsChain (· ≤ ·) → ∀ y ∈ r :: l, r ≤ y := by
  intro l; induction l generalizing r with
  | nil =>
    intro _ y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; exact hy ▸ le_rfl
  | cons z zs ih =>
    intro hch y hy; rcases List.mem_cons.mp hy with rfl | hy'
    · exact le_rfl
    · exact (List.isChain_cons_cons.mp hch).1.trans (ih z (List.isChain_cons_cons.mp hch).2 y hy')

private lemma isChain_step_le_imp_le {d : ℕ} (hd : 1 ≤ d) :
    ∀ l : List ℤ, l.IsChain (fun a b ↦ a + (d ^ 2 : ℤ) ≤ b) → l.IsChain (· ≤ ·) :=
  fun l ↦ List.IsChain.imp fun {a b} hab ↦ by
    have hd2 : (1 : ℤ) ≤ (d ^ 2 : ℤ) := by exact_mod_cast (Nat.one_le_pow 2 d hd)
    omega

private lemma splitByCuts_prop {d : ℕ} (hd : 1 ≤ d) :
    ∀ cs : List ℤ, cs.IsChain (fun a b ↦ a + (d ^ 2 : ℤ) ≤ b) →
      ∀ u v : ℤ, cs.head? = some u → cs.getLast? = some v → 2 ≤ cs.length →
      (∀ p ∈ splitByCuts d cs,
        p.1 ≤ p.2 ∧ ((p.2 - p.1 + 1).toNat = d ∨ (p.2 - p.1 + 1).toNat = d + 1) ∧
        u ≤ p.1 ∧ p.2 ≤ v - 1) ∧
      ((splitByCuts d cs).Pairwise fun p q ↦ p.2 < q.1) ∧
      (⋃ p ∈ splitByCuts d cs, Set.Icc p.1 p.2) = Set.Icc u (v - 1) ∧
      (∀ p ∈ splitByCuts d cs, ∀ c ∈ cs, c ≤ p.1 ∨ p.2 + 1 ≤ c) := by
  intro cs; induction cs with
  | nil => intro _ _ _ hhead; simp at hhead
  | cons a rest ih =>
    cases rest with
    | nil => intro _ _ _ _ _ hlen; simp at hlen
    | cons b tail =>
      intro hchain u v hhead hlast _
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      have hab : a + (d ^ 2 : ℤ) ≤ b := (List.isChain_cons_cons.mp hchain).1
      have hct := (List.isChain_cons_cons.mp hchain).2
      have hd2Z : (1 : ℤ) ≤ (d ^ 2 : ℤ) := by exact_mod_cast (Nat.one_le_pow 2 d hd)
      have hL : d ^ 2 ≤ (b - a).toNat := by
        have h1 : ((d ^ 2 : ℕ) : ℤ) ≤ b - a := by exact_mod_cast (by linarith : (d ^ 2 : ℤ) ≤ b - a)
        omega
      obtain ⟨hb_prop, hb_pw, hb_union⟩ := splitBlock_prop (a := a) hd hL
      rw [show a + ((b - a).toNat : ℤ) - 1 = b - 1 by omega] at hb_union
      cases tail with
      | nil =>
        have hvb : b = v := by simpa using hlast
        subst hvb
        rw [show splitByCuts d [a, b] = splitBlock a (b - a).toNat d by simp [splitByCuts]]
        refine ⟨fun p hp ↦ ?_, hb_pw, hb_union, fun p hp c hc ↦ ?_⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hb_prop p hp; exact ⟨h1, h2, h3, by omega⟩
        · obtain ⟨_, _, h3, h4⟩ := hb_prop p hp
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact Or.inl h3
          · simp only [List.mem_singleton] at hc'; subst hc'; exact Or.inr (by omega)
      | cons c₀ tail₀ =>
        obtain ⟨ht_prop, ht_pw, ht_union, ht_cuts⟩ := ih hct b v rfl hlast (by simp)
        have hbv : b ≤ v - 1 := by
          have hbc₀ : b + (d ^ 2 : ℤ) ≤ c₀ := (List.isChain_cons_cons.mp hct).1
          have hcv := isChain_le_mem c₀ tail₀
            (isChain_step_le_imp_le hd (c₀ :: tail₀) (List.isChain_cons_cons.mp hct).2)
            v (List.mem_of_getLast? hlast)
          omega
        have hsp : splitByCuts d (a :: b :: c₀ :: tail₀) =
            splitBlock a (b - a).toNat d ++ splitByCuts d (b :: c₀ :: tail₀) := rfl
        rw [hsp]
        refine ⟨fun p hp ↦ ?_, ?_, ?_, fun p hp x hx ↦ ?_⟩
        · rcases List.mem_append.mp hp with hp1 | hp2
          · obtain ⟨h1, h2, h3, h4⟩ := hb_prop p hp1; exact ⟨h1, h2, h3, by omega⟩
          · obtain ⟨h1, h2, h3, h4⟩ := ht_prop p hp2; exact ⟨h1, h2, by omega, h4⟩
        · rw [List.pairwise_append]; exact ⟨hb_pw, ht_pw, fun p hp q hq ↦ by
            have h1 := (hb_prop p hp).2.2.2; have h2 := (ht_prop q hq).2.2.1; omega⟩
        · ext x; simp only [Set.mem_iUnion, exists_prop, Set.mem_Icc]
          refine ⟨fun ⟨p, hp, hxp⟩ ↦ ?_, fun hx ↦ ?_⟩
          · rcases List.mem_append.mp hp with hp1 | hp2
            · have hm := Set.mem_Icc.mp (hb_union ▸ Set.mem_iUnion₂.mpr ⟨p, hp1, hxp⟩)
              exact ⟨hm.1, hm.2.trans (by omega)⟩
            · have hm := Set.mem_Icc.mp (ht_union ▸ Set.mem_iUnion₂.mpr ⟨p, hp2, hxp⟩)
              exact ⟨(by omega : a ≤ b).trans hm.1, hm.2⟩
          · by_cases hxb : x ≤ b - 1
            · obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp
                (hb_union.symm ▸ Set.mem_Icc.mpr ⟨hx.1, hxb⟩)
              exact ⟨p, List.mem_append_left _ hp, hxp⟩
            · obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp
                (ht_union.symm ▸ Set.mem_Icc.mpr ⟨by omega, hx.2⟩)
              exact ⟨p, List.mem_append_right _ hp, hxp⟩
        · rcases List.mem_append.mp hp with hp1 | hp2 <;> rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl (hb_prop p hp1).2.2.1
          · have hbx := isChain_le_mem b (c₀ :: tail₀)
              (isChain_step_le_imp_le hd (b :: c₀ :: tail₀) hct) x hx
            have hhi := (hb_prop p hp1).2.2.2; exact Or.inr (by omega)
          · have hlo := (ht_prop p hp2).2.2.1; exact Or.inl (by omega)
          · exact ht_cuts p hp2 x hx

private def coordIntervalsFrom (d : ℕ) (u v : ℤ) (Craw : Finset ℤ) :
    Finset {p : ℤ × ℤ // p.1 ≤ p.2} :=
  let cutSet : Finset ℤ := insert u (insert (v + 1) (Craw.filter fun c ↦ u < c ∧ c < v + 1))
  ((splitByCuts d (cutSet.sort (· ≤ ·))).filterMap
    fun p ↦ if hp : p.1 ≤ p.2 then some ⟨p, hp⟩ else none).toFinset

private lemma coordIntervalsFrom_spec {d : ℕ} (hd : 1 ≤ d) {u v : ℤ} (huv : u ≤ v)
    {Craw : Finset ℤ}
    (hsep : ∀ a ∈ insert u (insert (v + 1) Craw),
      ∀ b ∈ insert u (insert (v + 1) Craw), a ≠ b → (d ^ 2 : ℤ) ≤ |a - b|) :
    let P := coordIntervalsFrom d u v Craw
    (∀ p ∈ P, (p.val.2 - p.val.1 + 1).toNat = d ∨ (p.val.2 - p.val.1 + 1).toNat = d + 1) ∧
    (P : Set {p : ℤ × ℤ // p.1 ≤ p.2}).PairwiseDisjoint (fun p ↦ Set.Icc p.val.1 p.val.2) ∧
    (⋃ p ∈ P, Set.Icc p.val.1 p.val.2) = Set.Icc u v ∧
    (∀ p ∈ P, ∀ c ∈ Craw, c ≤ p.val.1 ∨ p.val.2 + 1 ≤ c) := by
  let cutSet : Finset ℤ := insert u (insert (v + 1) (Craw.filter fun c ↦ u < c ∧ c < v + 1))
  have hcut_sub : cutSet ⊆ insert u (insert (v + 1) Craw) := fun x hx ↦ by
    simp only [cutSet, Finset.mem_insert, Finset.mem_filter] at hx ⊢
    rcases hx with rfl | rfl | ⟨hxC, _⟩ <;> tauto
  have hne : cutSet.Nonempty := ⟨u, Finset.mem_insert_self _ _⟩
  have hmin : cutSet.min' hne = u := le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
    (Finset.le_min' _ _ _ fun x hx ↦ by
      simp only [cutSet, Finset.mem_insert, Finset.mem_filter] at hx
      rcases hx with rfl | rfl | ⟨_, hx1, _⟩ <;> omega)
  have hmax : cutSet.max' hne = v + 1 := le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ by
      simp only [cutSet, Finset.mem_insert, Finset.mem_filter] at hx
      rcases hx with rfl | rfl | ⟨_, _, hx2⟩ <;> omega)
    (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  let cs := cutSet.sort (· ≤ ·)
  have hlen : 2 ≤ cs.length := by
    have hcard : 2 ≤ cutSet.card := Finset.one_lt_card.mpr ⟨u, Finset.mem_insert_self _ _,
      v + 1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by omega⟩
    simpa [cs, Finset.length_sort] using hcard
  have hhead : cs.head? = some u := by
    rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega)), List.head_eq_getElem,
      Finset.sorted_zero_eq_min', hmin]
  have hlast : cs.getLast? = some (v + 1) := by
    rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)),
      List.getLast_eq_getElem, Finset.sorted_last_eq_max', hmax]
  have hchain : cs.IsChain (fun a b ↦ a + (d ^ 2 : ℤ) ≤ b) := by
    have hlt := (Finset.sortedLT_sort cutSet).isChain; rw [List.isChain_iff_getElem] at hlt ⊢
    intro k hk; have hkl : cs[k] < cs[k + 1] := hlt k hk
    have ha := hcut_sub ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega : k < cs.length)))
    have hb := hcut_sub ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega)))
    have hdist := hsep cs[k] ha cs[k + 1] hb (ne_of_lt hkl)
    rw [abs_of_neg (by omega)] at hdist; omega
  obtain ⟨hs_prop, hs_pw, hs_union, hs_cuts⟩ :=
    splitByCuts_prop hd cs hchain u (v + 1) hhead hlast hlen
  rw [show v + 1 - 1 = v by omega] at hs_union
  have hmem_iff : ∀ p : {p : ℤ × ℤ // p.1 ≤ p.2},
      p ∈ coordIntervalsFrom d u v Craw ↔ p.val ∈ splitByCuts d cs := fun p ↦ by
    simp only [coordIntervalsFrom, List.mem_toFinset, List.mem_filterMap]
    refine ⟨?_, fun hp ↦ ⟨p.val, hp, by simp [p.property]⟩⟩
    rintro ⟨q, hq, hsome⟩; split_ifs at hsome with hqle
    · simp only [Option.some.injEq] at hsome; subst hsome; exact hq
  refine ⟨fun p hp ↦ (hs_prop p.val ((hmem_iff p).mp hp)).2.1, ?_, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ hne12
    have hpw := List.pairwise_iff_get.mp hs_pw
    obtain ⟨i₁, hi₁⟩ := List.mem_iff_get.mp ((hmem_iff p₁).mp hp₁)
    obtain ⟨i₂, hi₂⟩ := List.mem_iff_get.mp ((hmem_iff p₂).mp hp₂)
    change Disjoint (Set.Icc p₁.val.1 p₁.val.2) (Set.Icc p₂.val.1 p₂.val.2)
    rw [Set.disjoint_left]; intro x hx₁ hx₂; rw [Set.mem_Icc] at hx₁ hx₂
    rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
    · have hlt' := hpw i₁ i₂ hlt; rw [hi₁, hi₂] at hlt'; omega
    · exact hne12 (Subtype.ext (hi₁.symm.trans ((congrArg _ heq).trans hi₂)))
    · have hlt' := hpw i₂ i₁ hgt; rw [hi₁, hi₂] at hlt'; omega
  · rw [← hs_union]; ext x; simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨p, hp, hxp⟩ ↦ ⟨p.val, (hmem_iff p).mp hp, hxp⟩,
      fun ⟨q, hq, hxq⟩ ↦ ⟨⟨q, (hs_prop q hq).1⟩, (hmem_iff _).mpr hq, hxq⟩⟩
  · intro p hp c hc; have hp' := (hmem_iff p).mp hp; obtain ⟨_, _, hlo, hhi⟩ := hs_prop p.val hp'
    by_cases hmid : u < c ∧ c < v + 1
    · exact hs_cuts p.val hp' c ((Finset.mem_sort _).mpr (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc, hmid⟩))))
    · rcases (by omega : c ≤ u ∨ v + 1 ≤ c) with hcu | hvc
      · exact Or.inl (hcu.trans hlo)
      · exact Or.inr (by omega)

private noncomputable def rectGridFrom {m : ℕ} (d : ℕ) (B : Combinatorics.Grid.GenIntRect m)
    (S : Finset (Combinatorics.Grid.GenIntRect m)) : Finset (Combinatorics.Grid.GenIntRect m) :=
  (Fintype.piFinset fun i : Fin m ↦ coordIntervalsFrom d (B.lower i) (B.upper i)
    (S.biUnion fun Q ↦ {Q.lower i, Q.upper i + 1})).image
    fun f ↦ ⟨fun i ↦ (f i).val.1, fun i ↦ (f i).val.2, fun i ↦ (f i).property⟩

private noncomputable def rectPartitionFrom {m : ℕ} (d : ℕ) (B : Combinatorics.Grid.GenIntRect m)
    (S : Finset (Combinatorics.Grid.GenIntRect m)) : Finset (Combinatorics.Grid.GenIntRect m) := by
  classical
  exact (rectGridFrom d B S).filter fun R ↦ ∀ Q ∈ S, Disjoint R.toSet Q.toSet

private lemma rectPartitionFrom_spec {m d : ℕ} (hd : 1 ≤ d)
    {B : Combinatorics.Grid.GenIntRect m} {S : Finset (Combinatorics.Grid.GenIntRect m)}
    (hsep : ∀ i : Fin m,
      let pts := insert (B.lower i) (insert (B.upper i + 1)
        (S.biUnion fun Q ↦ {Q.lower i, Q.upper i + 1}))
      ∀ a ∈ pts, ∀ b ∈ pts, a ≠ b → (d ^ 2 : ℤ) ≤ |a - b|) :
    let P := rectPartitionFrom d B S
    (∀ R ∈ P, ∀ i : Fin m, R.sideCard i = d ∨ R.sideCard i = d + 1) ∧
    (P : Set (Combinatorics.Grid.GenIntRect m)).PairwiseDisjoint
      Combinatorics.Grid.GenIntRect.toSet ∧
    (⋃ R ∈ P, R.toSet) = B.toSet \ ⋃ Q ∈ S, Q.toSet := by
  classical
  let Pi : Fin m → Finset {p : ℤ × ℤ // p.1 ≤ p.2} :=
    fun i ↦ coordIntervalsFrom d (B.lower i) (B.upper i)
      (S.biUnion fun Q ↦ {Q.lower i, Q.upper i + 1})
  have hPi := fun i ↦ coordIntervalsFrom_spec hd (B.le i) (hsep i)
  let toRect : (∀ i : Fin m, {p : ℤ × ℤ // p.1 ≤ p.2}) → Combinatorics.Grid.GenIntRect m :=
    fun f ↦ ⟨fun i ↦ (f i).val.1, fun i ↦ (f i).val.2, fun i ↦ (f i).property⟩
  have hgrid_union : (⋃ R ∈ rectGridFrom d B S, R.toSet) = B.toSet := by
    ext x; simp only [Set.mem_iUnion, exists_prop, rectGridFrom, Finset.mem_image,
      Fintype.mem_piFinset]
    refine ⟨?_, fun hxB ↦ ?_⟩
    · rintro ⟨R, ⟨f, hf, rfl⟩, hxR⟩ i
      exact Set.mem_Icc.mp ((hPi i).2.2.1 ▸ Set.mem_iUnion₂.mpr ⟨f i, hf i, hxR i⟩)
    · have hex : ∀ i : Fin m, ∃ p ∈ Pi i, x i ∈ Set.Icc p.val.1 p.val.2 := fun i ↦ by
        obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp ((hPi i).2.2.1.symm ▸ Set.mem_Icc.mpr (hxB i))
        exact ⟨p, hp, hxp⟩
      exact ⟨toRect fun i ↦ (hex i).choose,
        ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec.1, rfl⟩,
        fun i ↦ (hex i).choose_spec.2⟩
  have hgrid_align : ∀ R ∈ rectGridFrom d B S, ∀ Q ∈ S,
      R.toSet ⊆ Q.toSet ∨ Disjoint R.toSet Q.toSet := by
    intro R hR Q hQ; simp only [rectGridFrom, Finset.mem_image, Fintype.mem_piFinset] at hR
    obtain ⟨f, hf, rfl⟩ := hR
    by_cases hall : ∀ i : Fin m, Q.lower i ≤ (f i).val.1 ∧ (f i).val.2 ≤ Q.upper i
    · exact Or.inl fun x hx i ↦ ⟨(hall i).1.trans (hx i).1, (hx i).2.trans (hall i).2⟩
    · right; push Not at hall; obtain ⟨i, hnot⟩ := hall
      have h1 := (hPi i).2.2.2 (f i) (hf i) (Q.lower i)
        (Finset.mem_biUnion.mpr ⟨Q, hQ, Finset.mem_insert_self _ _⟩)
      have h2 := (hPi i).2.2.2 (f i) (hf i) (Q.upper i + 1)
        (Finset.mem_biUnion.mpr ⟨Q, hQ, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      rw [Set.disjoint_left]; intro x hxR hxQ
      have hxi := hxR i; have hyi := hxQ i; dsimp at hxi; omega
  refine ⟨?_, ?_, ?_⟩
  · intro R hR i; have hRg := (Finset.mem_filter.mp hR).1
    simp only [rectGridFrom, Finset.mem_image, Fintype.mem_piFinset] at hRg
    obtain ⟨f, hf, rfl⟩ := hRg; rw [Combinatorics.Grid.GenIntRect.sideCard_def]
    exact (hPi i).1 (f i) (hf i)
  · intro R₁ hR₁ R₂ hR₂ hne
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hR₁)).1
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hR₂)).1
    simp only [rectGridFrom, Finset.mem_image, Fintype.mem_piFinset] at h1 h2
    obtain ⟨f₁, hf₁, rfl⟩ := h1; obtain ⟨f₂, hf₂, rfl⟩ := h2
    have hex : ∃ i : Fin m, f₁ i ≠ f₂ i := by
      by_contra hall; push Not at hall; exact hne (congrArg toRect (funext hall))
    obtain ⟨i, hi⟩ := hex; change Disjoint (toRect f₁).toSet (toRect f₂).toSet
    rw [Set.disjoint_left]
    exact fun x hx₁ hx₂ ↦ Set.disjoint_left.mp ((hPi i).2.1 (hf₁ i) (hf₂ i) hi) (hx₁ i) (hx₂ i)
  · ext x; simp only [rectPartitionFrom, Set.mem_iUnion, exists_prop, Finset.mem_filter,
      Set.mem_sdiff, not_exists]
    refine ⟨fun ⟨R, ⟨hRg, hRdisj⟩, hxR⟩ ↦
        ⟨hgrid_union ▸ Set.mem_iUnion₂.mpr ⟨R, hRg, hxR⟩,
          fun Q ⟨hQS, hxQ⟩ ↦ Set.disjoint_left.mp (hRdisj Q hQS) hxR hxQ⟩,
      fun ⟨hxB, hxnotS⟩ ↦ ?_⟩
    obtain ⟨R, hRg, hxR⟩ := Set.mem_iUnion₂.mp (hgrid_union.symm ▸ hxB)
    exact ⟨R, ⟨hRg, fun Q hQS ↦ (hgrid_align R hRg Q hQS).resolve_left fun hsub ↦
      hxnotS Q ⟨hQS, hsub hxR⟩⟩, hxR⟩

end IntervalAndRectPartition

section SubgroupBoxAndRegionConstruction

private noncomputable def boxCuts {m n H : ℕ} (ι : (Fin m → ℤ) →+ (Fin n → ℤ)) (Rsep : ℕ)
    (X : Fin H → Set (addFreePart Bool (Fin n → ℤ)))
    (decX : ∀ j : Fin H, DecidablePred (· ∈ X j)) (h : ℕ)
    (boxFn : ∀ j : ℕ, j < h → addFreePart Bool (Fin n → ℤ) → Combinatorics.Grid.GenIntRect m)
    (x : addFreePart Bool (Fin n → ℤ)) (i : Fin m) : Finset ℤ :=
  (supBallFinset m (8 * Rsep)).biUnion fun g ↦
    (Finset.univ : Finset (Fin H)).biUnion fun j ↦
      if hj : j.val < h ∧ freeShift (ι g) x ∈ X j then
        {g i + (boxFn j.val hj.1 (freeShift (ι g) x)).lower i,
         g i + (boxFn j.val hj.1 (freeShift (ι g) x)).upper i + 1}
      else ∅

private noncomputable def boxRec {m n H : ℕ} (ι : (Fin m → ℤ) →+ (Fin n → ℤ)) (Rsep D : ℕ)
    (X : Fin H → Set (addFreePart Bool (Fin n → ℤ)))
    (decX : ∀ j : Fin H, DecidablePred (· ∈ X j))
    (h : ℕ) (x : addFreePart Bool (Fin n → ℤ)) : Combinatorics.Grid.GenIntRect m :=
  let cuts := boxCuts ι Rsep X decX h (fun j _ y ↦ boxRec ι Rsep D X decX j y) x
  { lower := fun i ↦ pickAvoid (-(2 * (Rsep : ℤ))) (-(Rsep : ℤ)) D (cuts i)
    upper := fun i ↦ pickAvoid ((Rsep : ℤ) + 1) (2 * (Rsep : ℤ) + 1) D (cuts i) - 1
    le := fun i ↦ by
      have hlo := pickAvoid_mem (a := -(2 * (Rsep : ℤ))) (b := -(Rsep : ℤ)) (by omega) D (cuts i)
      have hhi :=
        pickAvoid_mem (a := (Rsep : ℤ) + 1) (b := 2 * (Rsep : ℤ) + 1) (by omega) D (cuts i)
      rw [Finset.mem_Icc] at hlo hhi; omega }
termination_by h

private lemma boxRec_spec {m n H d : ℕ} (hd : 1 ≤ d) (ι : (Fin m → ℤ) →+ (Fin n → ℤ))
    {M : Set (addFreePart Bool (Fin n → ℤ))}
    {X : Fin H → Set (addFreePart Bool (Fin n → ℤ))}
    (decX : ∀ j : Fin H, DecidablePred (· ∈ X j))
    (hM_sep : IsSubgroupLInfSeparated ι (subgroupMarkerSep m d) M)
    (hX_sub : ∀ j, X j ⊆ M) (hX_disj : Pairwise fun j₁ j₂ ↦ Disjoint (X j₁) (X j₂))
    (h : ℕ) (x : addFreePart Bool (Fin n → ℤ)) (i : Fin m) :
    let Rsep := subgroupMarkerSep m d
    let B := boxRec ι Rsep (d ^ 2) X decX h x
    (-(2 * (Rsep : ℤ)) ≤ B.lower i ∧ B.lower i ≤ -(Rsep : ℤ)) ∧
    ((Rsep : ℤ) ≤ B.upper i ∧ B.upper i ≤ 2 * (Rsep : ℤ)) ∧
    ∀ g ∈ supBallFinset m (8 * Rsep), ∀ j : Fin H, j.val < h → freeShift (ι g) x ∈ X j →
      ((d ^ 2 : ℕ) : ℤ) ≤
        |B.lower i - (g i + (boxRec ι Rsep (d ^ 2) X decX j.val (freeShift (ι g) x)).lower i)| ∧
      ((d ^ 2 : ℕ) : ℤ) ≤
        |B.lower i -
          (g i + (boxRec ι Rsep (d ^ 2) X decX j.val (freeShift (ι g) x)).upper i + 1)| ∧
      ((d ^ 2 : ℕ) : ℤ) ≤
        |(B.upper i + 1) -
          (g i + (boxRec ι Rsep (d ^ 2) X decX j.val (freeShift (ι g) x)).lower i)| ∧
      ((d ^ 2 : ℕ) : ℤ) ≤
        |(B.upper i + 1) -
          (g i + (boxRec ι Rsep (d ^ 2) X decX j.val (freeShift (ι g) x)).upper i + 1)| := by
  classical
  let Rsep := subgroupMarkerSep m d
  have hD : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d hd
  have hR : 1 ≤ Rsep := Nat.succ_le_succ (Nat.zero_le _)
  let nearM := (supBallFinset m (8 * Rsep)).filter fun g ↦ freeShift (ι g) x ∈ M
  have hpack : nearM.card ≤ 17 ^ m := packing_bound_subgroup hR ι hM_sep x
  let cuts := boxCuts ι Rsep X decX h (fun j _ y ↦ boxRec ι Rsep (d ^ 2) X decX j y) x i
  have hcuts_sub : cuts ⊆ nearM.biUnion fun g ↦
      if hex : ∃ j : Fin H, j.val < h ∧ freeShift (ι g) x ∈ X j then
        let j := Classical.choose hex
        {g i + (boxRec ι Rsep (d ^ 2) X decX j.val (freeShift (ι g) x)).lower i,
         g i + (boxRec ι Rsep (d ^ 2) X decX j.val (freeShift (ι g) x)).upper i + 1}
      else ∅ := by
    intro c hc; simp only [cuts, boxCuts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hc
    obtain ⟨g, hgB, j, hj⟩ := hc; split_ifs at hj with hjcond
    · have hex : ∃ j' : Fin H, j'.val < h ∧ freeShift (ι g) x ∈ X j' := ⟨j, hjcond⟩
      have hj_eq : Classical.choose hex = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hX_disj hne) (Classical.choose_spec hex).2 hjcond.2
      refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨hgB, hX_sub j hjcond.2⟩, ?_⟩
      rw [dite_eq_left hex, hj_eq]; exact hj
    · simp at hj
  have hcuts_card : cuts.card ≤ 2 * 17 ^ m := by
    calc cuts.card
        ≤ (nearM.biUnion fun g ↦
            if hex : ∃ j : Fin H, j.val < h ∧ freeShift (ι g) x ∈ X j then
              let j := Classical.choose hex
              {g i + (boxRec ι Rsep (d ^ 2) X decX j.val (freeShift (ι g) x)).lower i,
               g i + (boxRec ι Rsep (d ^ 2) X decX j.val (freeShift (ι g) x)).upper i + 1}
            else ∅).card := Finset.card_le_card hcuts_sub
      _ ≤ ∑ _g ∈ nearM, 2 := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun g _ ↦ by
          split_ifs
          · exact (Finset.card_insert_le _ _).trans (by simp)
          · simp)
      _ = 2 * nearM.card := by simp [Nat.mul_comm]
      _ ≤ 2 * 17 ^ m := Nat.mul_le_mul_left 2 hpack
  have hbound : (2 * d ^ 2 + 1) * cuts.card < Rsep + 1 := by
    have h1 := Nat.mul_le_mul_left (2 * d ^ 2 + 1) hcuts_card
    change _ < 2 * 17 ^ m * (2 * d ^ 2 + 1) + 1 + 1; nlinarith
  obtain ⟨hlo_mem, hlo_dist⟩ := pickAvoid_spec (F := cuts) hD
    (a := -(2 * (Rsep : ℤ))) (b := -(Rsep : ℤ)) (by omega)
  obtain ⟨hhi_mem, hhi_dist⟩ := pickAvoid_spec (F := cuts) hD
    (a := (Rsep : ℤ) + 1) (b := 2 * (Rsep : ℤ) + 1) (by omega)
  rw [Finset.mem_Icc] at hlo_mem hhi_mem
  have hB_lo : (boxRec ι Rsep (d ^ 2) X decX h x).lower i =
      pickAvoid (-(2 * (Rsep : ℤ))) (-(Rsep : ℤ)) (d ^ 2) cuts := by rw [boxRec.eq_1]
  have hB_hi : (boxRec ι Rsep (d ^ 2) X decX h x).upper i =
      pickAvoid ((Rsep : ℤ) + 1) (2 * (Rsep : ℤ) + 1) (d ^ 2) cuts - 1 := by rw [boxRec.eq_1]
  refine ⟨hB_lo ▸ hlo_mem, by rw [hB_hi]; exact ⟨by omega, by omega⟩, fun g hgB j hjh hgx ↦ ?_⟩
  have hmem_cuts : ∀ z ∈ ({g i + (boxRec ι Rsep (d ^ 2) X decX j.val (freeShift (ι g) x)).lower i,
      g i + (boxRec ι Rsep (d ^ 2) X decX j.val (freeShift (ι g) x)).upper i + 1} : Finset ℤ),
      z ∈ cuts := fun z hz ↦ Finset.mem_biUnion.mpr ⟨g, hgB, Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ _, by rw [dite_eq_left ⟨hjh, hgx⟩]; exact hz⟩⟩
  refine ⟨hB_lo ▸ hlo_dist _ (hmem_cuts _ (Finset.mem_insert_self _ _)),
    hB_lo ▸ hlo_dist _ (hmem_cuts _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
    ?_, ?_⟩ <;> rw [hB_hi, sub_add_cancel]
  · exact hhi_dist _ (hmem_cuts _ (Finset.mem_insert_self _ _))
  · exact hhi_dist _ (hmem_cuts _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

private lemma exists_open_agree_pairs {m n H : ℕ} (ι : (Fin m → ℤ) →+ (Fin n → ℤ))
    {X : Fin H → Set (addFreePart Bool (Fin n → ℤ))} (hX : ∀ j, IsClopen (X j))
    {f : ℕ → addFreePart Bool (Fin n → ℤ) → Combinatorics.Grid.GenIntRect m}
    (S : Finset ((Fin m → ℤ) × Fin H)) (hf : ∀ p ∈ S, IsLocallyConstant (f p.2.val))
    (z₀ : addFreePart Bool (Fin n → ℤ)) :
    ∃ U : Set (addFreePart Bool (Fin n → ℤ)), IsOpen U ∧ z₀ ∈ U ∧
      ∀ z ∈ U, ∀ p ∈ S,
        (freeShift (ι p.1) z ∈ X p.2 ↔ freeShift (ι p.1) z₀ ∈ X p.2) ∧
        f p.2.val (freeShift (ι p.1) z) = f p.2.val (freeShift (ι p.1) z₀) := by
  classical
  have hloc : ∀ p ∈ S, ∃ U : Set (addFreePart Bool (Fin n → ℤ)), IsOpen U ∧ z₀ ∈ U ∧
      ∀ z ∈ U, (freeShift (ι p.1) z ∈ X p.2 ↔ freeShift (ι p.1) z₀ ∈ X p.2) ∧
        f p.2.val (freeShift (ι p.1) z) = f p.2.val (freeShift (ι p.1) z₀) := by
    intro p hp
    have h1 : ∃ U₁, IsOpen U₁ ∧ z₀ ∈ U₁ ∧
        ∀ z ∈ U₁, (freeShift (ι p.1) z ∈ X p.2 ↔ freeShift (ι p.1) z₀ ∈ X p.2) := by
      by_cases hx : freeShift (ι p.1) z₀ ∈ X p.2
      · exact ⟨freeShift (ι p.1) ⁻¹' X p.2, (hX p.2).isOpen.preimage (continuous_freeShift _),
          hx, fun z hz ↦ ⟨fun _ ↦ hx, fun _ ↦ hz⟩⟩
      · exact ⟨freeShift (ι p.1) ⁻¹' (X p.2)ᶜ,
          (hX p.2).isClosed.isOpen_compl.preimage (continuous_freeShift _), hx,
          fun z hz ↦ ⟨fun h ↦ False.elim (hz h), fun h ↦ False.elim (hx h)⟩⟩
    obtain ⟨U₁, hU₁o, hz₁, hU₁⟩ := h1
    rcases ((hf p hp).comp_continuous (continuous_freeShift (ι p.1))).exists_open z₀ with
      ⟨U₂, hU₂o, hz₂, hU₂⟩
    exact ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, ⟨hz₁, hz₂⟩, fun z hz ↦ ⟨hU₁ z hz.1, hU₂ z hz.2⟩⟩
  let U : (Fin m → ℤ) × Fin H → Set (addFreePart Bool (Fin n → ℤ)) := fun p ↦
    if hp : p ∈ S then (hloc p hp).choose else Set.univ
  refine ⟨⋂ p ∈ S, U p, S.finite_toSet.isOpen_biInter fun p hp ↦ ?_,
    Set.mem_iInter₂.mpr fun p hp ↦ ?_, fun z hz p hp ↦ ?_⟩
  · have hp' : p ∈ S := Finset.mem_coe.mp hp
    dsimp only [U]; rw [dite_eq_left hp']; exact (hloc p hp').choose_spec.1
  · dsimp only [U]; rw [dite_eq_left hp]; exact (hloc p hp).choose_spec.2.1
  · have hzu := Set.mem_iInter₂.mp hz p hp; dsimp only [U] at hzu; rw [dite_eq_left hp] at hzu
    exact (hloc p hp).choose_spec.2.2 z hzu

private lemma isLocallyConstant_boxRec {m n H : ℕ} (ι : (Fin m → ℤ) →+ (Fin n → ℤ)) (Rsep D : ℕ)
    {X : Fin H → Set (addFreePart Bool (Fin n → ℤ))}
    (decX : ∀ j : Fin H, DecidablePred (· ∈ X j)) (hX : ∀ j, IsClopen (X j))
    (h : ℕ) : IsLocallyConstant (boxRec ι Rsep D X decX h) := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    rw [IsLocallyConstant.iff_exists_open]; intro x₀
    let pairs := (supBallFinset m (8 * Rsep)) ×ˢ
      ((Finset.univ : Finset (Fin H)).filter fun j ↦ j.val < h)
    obtain ⟨U, hUo, hx₀U, hU⟩ := exists_open_agree_pairs ι hX (f := boxRec ι Rsep D X decX) pairs
      (fun p hp ↦ ih p.2.val (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2) x₀
    refine ⟨U, hUo, hx₀U, fun x hx ↦ ?_⟩
    have hcuts : ∀ i : Fin m,
        boxCuts ι Rsep X decX h (fun j _ y ↦ boxRec ι Rsep D X decX j y) x i =
        boxCuts ι Rsep X decX h (fun j _ y ↦ boxRec ι Rsep D X decX j y) x₀ i := fun i ↦
      Finset.biUnion_congr rfl fun g hg ↦ Finset.biUnion_congr rfl fun j _ ↦ by
        by_cases hjh : j.val < h
        · have hsp := hU x hx (g, j)
            (Finset.mem_product.mpr ⟨hg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjh⟩⟩)
          by_cases hgx : freeShift (ι g) x ∈ X j
          · have hgx₀ : freeShift (ι g) x₀ ∈ X j := hsp.1.mp hgx
            dsimp only; rw [dite_eq_left ⟨hjh, hgx⟩, dite_eq_left ⟨hjh, hgx₀⟩, hsp.2]
          · have hgx₀ : freeShift (ι g) x₀ ∉ X j := fun h0 ↦ hgx (hsp.1.mpr h0)
            rw [dite_eq_right (fun c ↦ hgx c.2), dite_eq_right (fun c ↦ hgx₀ c.2)]
        · rw [dite_eq_right (fun c ↦ hjh c.1), dite_eq_right (fun c ↦ hjh c.1)]
    rw [boxRec.eq_1, boxRec.eq_1]; ext i <;> simp only [hcuts i]

private noncomputable def shiftedBoxes {m n H : ℕ} (ι : (Fin m → ℤ) →+ (Fin n → ℤ)) (Rsep D : ℕ)
    (X : Fin H → Set (addFreePart Bool (Fin n → ℤ)))
    (decX : ∀ j : Fin H, DecidablePred (· ∈ X j))
    (h : Fin H) (x : addFreePart Bool (Fin n → ℤ)) : Finset (Combinatorics.Grid.GenIntRect m) :=
  (supBallFinset m (4 * Rsep)).biUnion fun g ↦
    (Finset.univ : Finset (Fin H)).biUnion fun j ↦
      if j.val < h.val ∧ freeShift (ι g) x ∈ X j then
        let B := boxRec ι Rsep D X decX j.val (freeShift (ι g) x)
        {⟨fun i ↦ g i + B.lower i, fun i ↦ g i + B.upper i, fun i ↦ by have hle := B.le i; omega⟩}
      else ∅

private lemma eq_of_mem_same_X {m n Rsep : ℕ} {ι : (Fin m → ℤ) →+ (Fin n → ℤ)}
    {Y : Set (addFreePart Bool (Fin n → ℤ))} (hR : 1 ≤ Rsep)
    (hY : IsSubgroupLInfSeparated ι (9 * Rsep) Y) {z : addFreePart Bool (Fin n → ℤ)}
    {g₁ g₂ : Fin m → ℤ} (hg₁ : intVecSupNorm g₁ ≤ 4 * Rsep) (hg₂ : intVecSupNorm g₂ ≤ 4 * Rsep)
    (h₁ : freeShift (ι g₁) z ∈ Y) (h₂ : freeShift (ι g₂) z ∈ Y) : g₁ = g₂ := by
  by_contra hne
  have hnorm : intVecSupNorm (g₁ - g₂) < 9 * Rsep := by
    rw [sub_eq_add_neg]
    have hle : intVecSupNorm (g₁ + -g₂) ≤ 4 * Rsep + 4 * Rsep :=
      (intVecSupNorm_add_le g₁ (-g₂)).trans
        (by rw [intVecSupNorm_neg]; exact Nat.add_le_add hg₁ hg₂)
    omega
  have hshift : freeShift (ι (g₁ - g₂)) (freeShift (ι g₂) z) = freeShift (ι g₁) z := by
    rw [← freeShift_add, ← map_add, sub_add_cancel]
  exact isSubgroupLInfSeparated_iff.mp hY (freeShift (ι g₂) z) h₂ (g₁ - g₂)
    (sub_ne_zero.mpr hne) hnorm (hshift.symm ▸ h₁)

private lemma shiftedBoxes_pts_sep {m n H d : ℕ} (hd : 1 ≤ d) (ι : (Fin m → ℤ) →+ (Fin n → ℤ))
    {M : Set (addFreePart Bool (Fin n → ℤ))}
    {X : Fin H → Set (addFreePart Bool (Fin n → ℤ))}
    (decX : ∀ j : Fin H, DecidablePred (· ∈ X j))
    (hM_sep : IsSubgroupLInfSeparated ι (subgroupMarkerSep m d) M)
    (hX_sub : ∀ j, X j ⊆ M) (hX_disj : Pairwise fun j₁ j₂ ↦ Disjoint (X j₁) (X j₂))
    (hX_sep : ∀ j, IsSubgroupLInfSeparated ι (9 * subgroupMarkerSep m d) (X j))
    (h : Fin H) (x : addFreePart Bool (Fin n → ℤ)) (i : Fin m) :
    let Rsep := subgroupMarkerSep m d
    let B := boxRec ι Rsep (d ^ 2) X decX h.val x
    let S := shiftedBoxes ι Rsep (d ^ 2) X decX h x
    let pts := insert (B.lower i) (insert (B.upper i + 1)
      (S.biUnion fun Q ↦ {Q.lower i, Q.upper i + 1}))
    ∀ a ∈ pts, ∀ b ∈ pts, a ≠ b → ((d ^ 2 : ℕ) : ℤ) ≤ |a - b| := by
  let Rsep := subgroupMarkerSep m d
  have hR : 1 ≤ Rsep := Nat.succ_le_succ (Nat.zero_le _)
  have hDR : d ^ 2 ≤ 2 * Rsep := by
    have hK : 1 ≤ 17 ^ m := Nat.one_le_pow m 17 (by decide)
    change d ^ 2 ≤ 2 * (2 * 17 ^ m * (2 * d ^ 2 + 1) + 1); nlinarith
  let B := boxRec ι Rsep (d ^ 2) X decX h.val x
  let S := shiftedBoxes ι Rsep (d ^ 2) X decX h x
  have hB := boxRec_spec hd ι decX hM_sep hX_sub hX_disj h.val x i
  have hfromS : ∀ c ∈ S.biUnion fun Q ↦ {Q.lower i, Q.upper i + 1},
      ∃ g ∈ supBallFinset m (4 * Rsep), ∃ j : Fin H, j.val < h.val ∧ freeShift (ι g) x ∈ X j ∧
        (c = g i + (boxRec ι Rsep (d ^ 2) X decX j.val (freeShift (ι g) x)).lower i ∨
         c = g i + (boxRec ι Rsep (d ^ 2) X decX j.val (freeShift (ι g) x)).upper i + 1) := by
    intro c hc; obtain ⟨Q, hQS, hcQ⟩ := Finset.mem_biUnion.mp hc
    simp only [S, shiftedBoxes, Finset.mem_biUnion, Finset.mem_univ, true_and] at hQS
    obtain ⟨g, hgB, j, hj⟩ := hQS; split_ifs at hj with hjcond
    · rw [Finset.mem_singleton] at hj
      rcases Finset.mem_insert.mp hcQ with rfl | hcQ'
      · exact ⟨g, hgB, j, hjcond.1, hjcond.2, Or.inl (by rw [hj])⟩
      · rw [Finset.mem_singleton] at hcQ'
        exact ⟨g, hgB, j, hjcond.1, hjcond.2, Or.inr (by rw [hcQ', hj])⟩
    · simp at hj
  have hB_vs_gj : ∀ (bB : ℤ) (g : Fin m → ℤ) (j : Fin H),
      (bB = B.lower i ∨ bB = B.upper i + 1) → g ∈ supBallFinset m (4 * Rsep) →
      j.val < h.val → freeShift (ι g) x ∈ X j → ∀ c : ℤ,
      (c = g i + (boxRec ι Rsep (d ^ 2) X decX j.val (freeShift (ι g) x)).lower i ∨
       c = g i + (boxRec ι Rsep (d ^ 2) X decX j.val (freeShift (ι g) x)).upper i + 1) →
      ((d ^ 2 : ℕ) : ℤ) ≤ |bB - c| := by
    intro bB g j hbB hgB hjh hgx c hc
    have havoid := hB.2.2 g
      (mem_supBallFinset_iff.mpr ((mem_supBallFinset_iff.mp hgB).trans (by omega))) j hjh hgx
    rcases hbB with rfl | rfl <;> rcases hc with rfl | rfl
    · exact havoid.1
    · exact havoid.2.1
    · exact havoid.2.2.1
    · exact havoid.2.2.2
  have hgj_vs_gj : ∀ g₁ ∈ supBallFinset m (4 * Rsep), ∀ j₁ : Fin H,
      freeShift (ι g₁) x ∈ X j₁ → ∀ g₂ ∈ supBallFinset m (4 * Rsep), ∀ j₂ : Fin H,
      freeShift (ι g₂) x ∈ X j₂ → ∀ c₁ c₂ : ℤ,
      (c₁ = g₁ i + (boxRec ι Rsep (d ^ 2) X decX j₁.val (freeShift (ι g₁) x)).lower i ∨
       c₁ = g₁ i + (boxRec ι Rsep (d ^ 2) X decX j₁.val (freeShift (ι g₁) x)).upper i + 1) →
      (c₂ = g₂ i + (boxRec ι Rsep (d ^ 2) X decX j₂.val (freeShift (ι g₂) x)).lower i ∨
       c₂ = g₂ i + (boxRec ι Rsep (d ^ 2) X decX j₂.val (freeShift (ι g₂) x)).upper i + 1) →
      c₁ ≠ c₂ → ((d ^ 2 : ℕ) : ℤ) ≤ |c₁ - c₂| := by
    intro g₁ hg₁ j₁ hgx₁ g₂ hg₂ j₂ hgx₂ c₁ c₂ hc₁ hc₂ hne
    by_cases heq_j : j₁ = j₂
    · subst heq_j
      have heq_g : g₁ = g₂ := eq_of_mem_same_X hR (hX_sep j₁) (mem_supBallFinset_iff.mp hg₁)
        (mem_supBallFinset_iff.mp hg₂) hgx₁ hgx₂
      subst heq_g
      have hspec := boxRec_spec hd ι decX hM_sep hX_sub hX_disj j₁.val (freeShift (ι g₁) x) i
      dsimp only [Rsep] at hc₁ hc₂ ⊢
      rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
      · exact (hne rfl).elim
      · have h1 := hspec.1.2; have h2 := hspec.2.1.1; rw [abs_of_neg (by omega)]; omega
      · have h1 := hspec.1.2; have h2 := hspec.2.1.1; rw [abs_of_nonneg (by omega)]; omega
      · exact (hne rfl).elim
    · have haux : ∀ (ga gb : Fin m → ℤ) (ja jb : Fin H),
          ga ∈ supBallFinset m (4 * Rsep) → gb ∈ supBallFinset m (4 * Rsep) →
          ja.val < jb.val → freeShift (ι ga) x ∈ X ja → freeShift (ι gb) x ∈ X jb → ∀ ca cb : ℤ,
          (ca = ga i + (boxRec ι Rsep (d ^ 2) X decX ja.val (freeShift (ι ga) x)).lower i ∨
           ca = ga i + (boxRec ι Rsep (d ^ 2) X decX ja.val (freeShift (ι ga) x)).upper i + 1) →
          (cb = gb i + (boxRec ι Rsep (d ^ 2) X decX jb.val (freeShift (ι gb) x)).lower i ∨
           cb = gb i + (boxRec ι Rsep (d ^ 2) X decX jb.val (freeShift (ι gb) x)).upper i + 1) →
          ((d ^ 2 : ℕ) : ℤ) ≤ |cb - ca| := by
        intro ga gb ja jb hga hgb hjab hgax hgbx ca cb hca hcb
        have hdiff_B : ga - gb ∈ supBallFinset m (8 * Rsep) := by
          rw [mem_supBallFinset_iff, sub_eq_add_neg]
          have ha := mem_supBallFinset_iff.mp hga; have hb := mem_supBallFinset_iff.mp hgb
          exact (intVecSupNorm_add_le ga (-gb)).trans (by rw [intVecSupNorm_neg]; omega)
        have hshift : freeShift (ι (ga - gb)) (freeShift (ι gb) x) = freeShift (ι ga) x := by
          rw [← freeShift_add, ← map_add, sub_add_cancel]
        have havoid := (boxRec_spec hd ι decX hM_sep hX_sub hX_disj jb.val
          (freeShift (ι gb) x) i).2.2 (ga - gb) hdiff_B ja hjab (hshift.symm ▸ hgax)
        have heq_box : boxRec ι Rsep (d ^ 2) X decX ja.val
            (freeShift (ι (ga - gb)) (freeShift (ι gb) x)) =
            boxRec ι Rsep (d ^ 2) X decX ja.val (freeShift (ι ga) x) := by rw [hshift]
        let Ba := boxRec ι Rsep (d ^ 2) X decX ja.val (freeShift (ι ga) x)
        let Bb := boxRec ι Rsep (d ^ 2) X decX jb.val (freeShift (ι gb) x)
        rcases hcb with rfl | rfl <;> rcases hca with rfl | rfl
        · have h1 := havoid.1; rw [heq_box] at h1
          rwa [show gb i + Bb.lower i - (ga i + Ba.lower i) =
            Bb.lower i - ((ga - gb) i + Ba.lower i) by simp only [Pi.sub_apply]; ring]
        · have h2 := havoid.2.1; rw [heq_box] at h2
          rwa [show gb i + Bb.lower i - (ga i + Ba.upper i + 1) =
            Bb.lower i - ((ga - gb) i + Ba.upper i + 1) by simp only [Pi.sub_apply]; ring]
        · have h3 := havoid.2.2.1; rw [heq_box] at h3
          rwa [show gb i + Bb.upper i + 1 - (ga i + Ba.lower i) =
            Bb.upper i + 1 - ((ga - gb) i + Ba.lower i) by simp only [Pi.sub_apply]; ring]
        · have h4 := havoid.2.2.2; rw [heq_box] at h4
          rwa [show gb i + Bb.upper i + 1 - (ga i + Ba.upper i + 1) =
            Bb.upper i + 1 - ((ga - gb) i + Ba.upper i + 1) by simp only [Pi.sub_apply]; ring]
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne heq_j) with h12 | h21
      · rw [abs_sub_comm]; exact haux g₁ g₂ j₁ j₂ hg₁ hg₂ h12 hgx₁ hgx₂ c₁ c₂ hc₁ hc₂
      · exact haux g₂ g₁ j₂ j₁ hg₂ hg₁ h21 hgx₂ hgx₁ c₂ c₁ hc₂ hc₁
  dsimp only; intro a ha b hb hab; simp only [Finset.mem_insert] at ha hb
  rcases ha with rfl | rfl | haS <;> rcases hb with rfl | rfl | hbS
  · exact (hab rfl).elim
  · have h1 := hB.1.2; have h2 := hB.2.1.1; rw [abs_of_neg (by omega)]; omega
  · obtain ⟨g, hgB, j, hjh, hgx, hc⟩ := hfromS b hbS
    exact hB_vs_gj (B.lower i) g j (Or.inl rfl) hgB hjh hgx b hc
  · have h1 := hB.1.2; have h2 := hB.2.1.1; rw [abs_of_nonneg (by omega)]; omega
  · exact (hab rfl).elim
  · obtain ⟨g, hgB, j, hjh, hgx, hc⟩ := hfromS b hbS
    exact hB_vs_gj (B.upper i + 1) g j (Or.inr rfl) hgB hjh hgx b hc
  · obtain ⟨g, hgB, j, hjh, hgx, hc⟩ := hfromS a haS
    rw [abs_sub_comm]; exact hB_vs_gj (B.lower i) g j (Or.inl rfl) hgB hjh hgx a hc
  · obtain ⟨g, hgB, j, hjh, hgx, hc⟩ := hfromS a haS
    rw [abs_sub_comm]; exact hB_vs_gj (B.upper i + 1) g j (Or.inr rfl) hgB hjh hgx a hc
  · obtain ⟨g₁, hg₁, j₁, _, hgx₁, hc₁⟩ := hfromS a haS
    obtain ⟨g₂, hg₂, j₂, _, hgx₂, hc₂⟩ := hfromS b hbS
    exact hgj_vs_gj g₁ hg₁ j₁ hgx₁ g₂ hg₂ j₂ hgx₂ a b hc₁ hc₂ hab

private def HasCanonicalOwner {m n H : ℕ} (ι : (Fin m → ℤ) →+ (Fin n → ℤ)) (Rsep D : ℕ)
    (X : Fin H → Set (addFreePart Bool (Fin n → ℤ)))
    (decX : ∀ j : Fin H, DecidablePred (· ∈ X j))
    (z : addFreePart Bool (Fin n → ℤ)) (h : Fin H) (g : Fin m → ℤ) : Prop :=
  g ∈ supBallFinset m (2 * Rsep) ∧ freeShift (ι g) z ∈ X h ∧
  (-g) ∈ (boxRec ι Rsep D X decX h.val (freeShift (ι g) z)).toSet ∧
  ∀ j : Fin H, j.val < h.val → ∀ g' ∈ supBallFinset m (2 * Rsep),
    freeShift (ι g') z ∈ X j → (-g') ∉ (boxRec ι Rsep D X decX j.val (freeShift (ι g') z)).toSet

private lemma exists_hasCanonicalOwner {m n H d : ℕ} (hd : 1 ≤ d)
    (ι : (Fin m → ℤ) →+ (Fin n → ℤ))
    {M : Set (addFreePart Bool (Fin n → ℤ))}
    {X : Fin H → Set (addFreePart Bool (Fin n → ℤ))}
    (decX : ∀ j : Fin H, DecidablePred (· ∈ X j))
    (hM_sep : IsSubgroupLInfSeparated ι (subgroupMarkerSep m d) M)
    (hM_cov : IsSubgroupLInfCovering ι (subgroupMarkerSep m d) M)
    (hX_sub : ∀ j, X j ⊆ M) (hX_disj : Pairwise fun j₁ j₂ ↦ Disjoint (X j₁) (X j₂))
    (hX_union : (⋃ j : Fin H, X j) = M) (z : addFreePart Bool (Fin n → ℤ)) :
    ∃ (h : Fin H) (g : Fin m → ℤ),
      HasCanonicalOwner ι (subgroupMarkerSep m d) (d ^ 2) X decX z h g := by
  classical
  let Rsep := subgroupMarkerSep m d
  have hex : ∃ k : ℕ, ∃ hk : k < H, ∃ g ∈ supBallFinset m (2 * Rsep),
      freeShift (ι g) z ∈ X ⟨k, hk⟩ ∧
      (-g) ∈ (boxRec ι Rsep (d ^ 2) X decX k (freeShift (ι g) z)).toSet := by
    rcases isSubgroupLInfCovering_iff.mp hM_cov z with ⟨g₀, hg₀R, hg₀M⟩
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hX_union.symm ▸ hg₀M)
    refine ⟨j₀.val, j₀.isLt, g₀, mem_supBallFinset_iff.mpr (by omega), hj₀, fun i ↦ ?_⟩
    have hspec := boxRec_spec hd ι decX hM_sep hX_sub hX_disj j₀.val (freeShift (ι g₀) z) i
    have hgi : (g₀ i).natAbs ≤ Rsep := (natAbs_le_intVecSupNorm g₀ i).trans (by omega)
    have h1 := hspec.1.2; have h2 := hspec.2.1.1
    dsimp only [Rsep, Pi.neg_apply] at hgi ⊢; omega
  obtain ⟨hk₀, g, hgB, hgx, hbox⟩ := Nat.find_spec hex
  exact ⟨⟨Nat.find hex, hk₀⟩, g, hgB, hgx, hbox,
    fun j hjlt g' hg'B hg'x hg'box ↦ Nat.find_min hex hjlt ⟨j.isLt, g', hg'B, hg'x, hg'box⟩⟩

private lemma hasCanonicalOwner_unique {m n H : ℕ} {ι : (Fin m → ℤ) →+ (Fin n → ℤ)}
    {Rsep : ℕ} (hR : 1 ≤ Rsep) (D : ℕ)
    {X : Fin H → Set (addFreePart Bool (Fin n → ℤ))}
    (decX : ∀ j : Fin H, DecidablePred (· ∈ X j))
    (hX_sep : ∀ j, IsSubgroupLInfSeparated ι (9 * Rsep) (X j))
    {z : addFreePart Bool (Fin n → ℤ)} {h₁ h₂ : Fin H} {g₁ g₂ : Fin m → ℤ}
    (ho₁ : HasCanonicalOwner ι Rsep D X decX z h₁ g₁)
    (ho₂ : HasCanonicalOwner ι Rsep D X decX z h₂ g₂) : h₁ = h₂ ∧ g₁ = g₂ := by
  have heq_h : h₁ = h₂ := by
    rcases lt_trichotomy h₁.val h₂.val with hlt | heq | hgt
    · exact (ho₂.2.2.2 h₁ hlt g₁ ho₁.1 ho₁.2.1 ho₁.2.2.1).elim
    · exact Fin.ext heq
    · exact (ho₁.2.2.2 h₂ hgt g₂ ho₂.1 ho₂.2.1 ho₂.2.2.1).elim
  subst heq_h
  exact ⟨rfl, eq_of_mem_same_X hR (hX_sep h₁)
    ((mem_supBallFinset_iff.mp ho₁.1).trans (by omega))
    ((mem_supBallFinset_iff.mp ho₂.1).trans (by omega)) ho₁.2.1 ho₂.2.1⟩

private lemma hasCanonicalOwner_iff_mem_rectPartition {m n H d : ℕ} (hd : 1 ≤ d)
    (ι : (Fin m → ℤ) →+ (Fin n → ℤ))
    {M : Set (addFreePart Bool (Fin n → ℤ))}
    {X : Fin H → Set (addFreePart Bool (Fin n → ℤ))}
    (decX : ∀ j : Fin H, DecidablePred (· ∈ X j))
    (hM_sep : IsSubgroupLInfSeparated ι (subgroupMarkerSep m d) M)
    (hX_sub : ∀ j, X j ⊆ M) (hX_disj : Pairwise fun j₁ j₂ ↦ Disjoint (X j₁) (X j₂))
    (hX_sep : ∀ j, IsSubgroupLInfSeparated ι (9 * subgroupMarkerSep m d) (X j))
    (z : addFreePart Bool (Fin n → ℤ)) (h : Fin H) (g : Fin m → ℤ) :
    let Rsep := subgroupMarkerSep m d
    HasCanonicalOwner ι Rsep (d ^ 2) X decX z h g ↔
      g ∈ supBallFinset m (2 * Rsep) ∧ freeShift (ι g) z ∈ X h ∧
      (-g) ∈ ⋃ R ∈ rectPartitionFrom d (boxRec ι Rsep (d ^ 2) X decX h.val (freeShift (ι g) z))
        (shiftedBoxes ι Rsep (d ^ 2) X decX h (freeShift (ι g) z)), R.toSet := by
  dsimp only
  let Rsep := subgroupMarkerSep m d
  rw [(rectPartitionFrom_spec hd (shiftedBoxes_pts_sep hd ι decX hM_sep hX_sub hX_disj hX_sep
    h (freeShift (ι g) z))).2.2]
  refine ⟨fun ho ↦ ⟨ho.1, ho.2.1, ho.2.2.1, fun hmem ↦ ?_⟩,
    fun ⟨hgB, hgx, hbox, hnot⟩ ↦ ⟨hgB, hgx, hbox, fun j hjlt g' hg'B hg'x hg'box ↦ ?_⟩⟩
  · obtain ⟨Q, hQS, hngQ⟩ := Set.mem_iUnion₂.mp hmem
    simp only [shiftedBoxes, Finset.mem_biUnion, Finset.mem_univ, true_and] at hQS
    obtain ⟨g₀, hg₀B, j, hj⟩ := hQS; split_ifs at hj with hjcond
    · rw [Finset.mem_singleton] at hj; subst hj
      have hng_mem : -(g₀ + g) ∈
          (boxRec ι Rsep (d ^ 2) X decX j.val (freeShift (ι g₀) (freeShift (ι g) z))).toSet :=
        fun i ↦ by
          have hqi := hngQ i; dsimp only [Rsep, Pi.neg_apply, Pi.add_apply] at hqi ⊢; omega
      have hsum_B : g₀ + g ∈ supBallFinset m (2 * Rsep) := by
        rw [mem_supBallFinset_iff, intVecSupNorm_le_iff]; intro i
        have hbi := hng_mem i
        have hspec := boxRec_spec hd ι decX hM_sep hX_sub hX_disj j.val
          (freeShift (ι g₀) (freeShift (ι g) z)) i
        have h1 := hspec.1.1; have h2 := hspec.2.1.2
        dsimp only [Rsep, Pi.neg_apply, Pi.add_apply] at hbi ⊢; omega
      have hsh : freeShift (ι (g₀ + g)) z = freeShift (ι g₀) (freeShift (ι g) z) := by
        rw [map_add, freeShift_add]
      exact ho.2.2.2 j hjcond.1 (g₀ + g) hsum_B (hsh.symm ▸ hjcond.2) (hsh.symm ▸ hng_mem)
    · simp at hj
  · apply hnot; let g₀ := g' - g
    have hg₀B : g₀ ∈ supBallFinset m (4 * Rsep) := by
      rw [mem_supBallFinset_iff]; have h1 := mem_supBallFinset_iff.mp hg'B
      have h2 := mem_supBallFinset_iff.mp hgB
      exact (intVecSupNorm_add_le g' (-g)).trans (by rw [intVecSupNorm_neg]; omega)
    have hshift : freeShift (ι g₀) (freeShift (ι g) z) = freeShift (ι g') z := by
      rw [← freeShift_add, ← map_add, sub_add_cancel]
    let B := boxRec ι Rsep (d ^ 2) X decX j.val (freeShift (ι g₀) (freeShift (ι g) z))
    refine Set.mem_iUnion₂.mpr ⟨⟨fun i ↦ g₀ i + B.lower i, fun i ↦ g₀ i + B.upper i,
      fun i ↦ by have hle := B.le i; omega⟩, ?_, fun i ↦ ?_⟩
    · simp only [shiftedBoxes, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨g₀, hg₀B, j, by rw [ite_eq_left ⟨hjlt, hshift.symm ▸ hg'x⟩, Finset.mem_singleton]⟩
    · have hbi := hg'box i; rw [← hshift] at hbi
      dsimp only [B, Rsep, g₀, Pi.neg_apply, Pi.sub_apply] at hbi ⊢; omega

private noncomputable def canonicalRect {m n H : ℕ} (ι : (Fin m → ℤ) →+ (Fin n → ℤ))
    (Rsep d : ℕ) (X : Fin H → Set (addFreePart Bool (Fin n → ℤ)))
    (decX : ∀ j : Fin H, DecidablePred (· ∈ X j))
    (z : addFreePart Bool (Fin n → ℤ)) : Combinatorics.Grid.GenIntRect m := by
  classical
  let D := d ^ 2
  exact if hex : ∃ (h : Fin H) (g : Fin m → ℤ), HasCanonicalOwner ι Rsep D X decX z h g then
    let h := Classical.choose hex
    let g := Classical.choose (Classical.choose_spec hex)
    let P := rectPartitionFrom d (boxRec ι Rsep D X decX h.val (freeShift (ι g) z))
      (shiftedBoxes ι Rsep D X decX h (freeShift (ι g) z))
    if hR : ∃ R₀ ∈ P, (-g) ∈ R₀.toSet then
      let R₀ := Classical.choose hR
      ⟨fun i ↦ R₀.lower i + g i, fun i ↦ R₀.upper i + g i,
        fun i ↦ by have hle := R₀.le i; omega⟩
    else ⟨0, 0, fun _ ↦ le_rfl⟩
  else ⟨0, 0, fun _ ↦ le_rfl⟩

private lemma canonicalRect_eq_of_mem {m n H d : ℕ} (hd : 1 ≤ d)
    (ι : (Fin m → ℤ) →+ (Fin n → ℤ))
    {M : Set (addFreePart Bool (Fin n → ℤ))}
    {X : Fin H → Set (addFreePart Bool (Fin n → ℤ))}
    (decX : ∀ j : Fin H, DecidablePred (· ∈ X j))
    (hM_sep : IsSubgroupLInfSeparated ι (subgroupMarkerSep m d) M)
    (hX_sub : ∀ j, X j ⊆ M) (hX_disj : Pairwise fun j₁ j₂ ↦ Disjoint (X j₁) (X j₂))
    (hX_sep : ∀ j, IsSubgroupLInfSeparated ι (9 * subgroupMarkerSep m d) (X j))
    {z : addFreePart Bool (Fin n → ℤ)} {h : Fin H} {g : Fin m → ℤ}
    {R₀ : Combinatorics.Grid.GenIntRect m}
    (ho : HasCanonicalOwner ι (subgroupMarkerSep m d) (d ^ 2) X decX z h g)
    (hR₀_mem : R₀ ∈ rectPartitionFrom d
      (boxRec ι (subgroupMarkerSep m d) (d ^ 2) X decX h.val (freeShift (ι g) z))
      (shiftedBoxes ι (subgroupMarkerSep m d) (d ^ 2) X decX h (freeShift (ι g) z)))
    (hg_mem : (-g) ∈ R₀.toSet) :
    canonicalRect ι (subgroupMarkerSep m d) d X decX z =
      ⟨fun i ↦ R₀.lower i + g i, fun i ↦ R₀.upper i + g i,
        fun i ↦ by have hle := R₀.le i; omega⟩ := by
  classical
  let Rsep := subgroupMarkerSep m d
  have hex : ∃ (h' : Fin H) (g' : Fin m → ℤ), HasCanonicalOwner ι Rsep (d ^ 2) X decX z h' g' :=
    ⟨h, g, ho⟩
  obtain ⟨hh_eq, hg_eq⟩ := hasCanonicalOwner_unique (Nat.succ_le_succ (Nat.zero_le _)) (d ^ 2)
    decX hX_sep (Classical.choose_spec (Classical.choose_spec hex)) ho
  set h' := Classical.choose hex; set g' := Classical.choose (Classical.choose_spec hex)
  have hP_eq : rectPartitionFrom d (boxRec ι Rsep (d ^ 2) X decX h'.val (freeShift (ι g') z))
      (shiftedBoxes ι Rsep (d ^ 2) X decX h' (freeShift (ι g') z)) =
      rectPartitionFrom d (boxRec ι Rsep (d ^ 2) X decX h.val (freeShift (ι g) z))
      (shiftedBoxes ι Rsep (d ^ 2) X decX h (freeShift (ι g) z)) := by rw [hh_eq, hg_eq]
  have hR_ex : ∃ R₁ ∈ rectPartitionFrom d (boxRec ι Rsep (d ^ 2) X decX h'.val (freeShift (ι g') z))
      (shiftedBoxes ι Rsep (d ^ 2) X decX h' (freeShift (ι g') z)), (-g') ∈ R₁.toSet := by
    rw [hP_eq, hg_eq]; exact ⟨R₀, hR₀_mem, hg_mem⟩
  have hR₁_spec := Classical.choose_spec hR_ex
  have hpw := (rectPartitionFrom_spec hd (shiftedBoxes_pts_sep hd ι decX hM_sep hX_sub hX_disj
    hX_sep h (freeShift (ι g) z))).2.1
  have hR₁_eq : Classical.choose hR_ex = R₀ := by
    by_contra hne
    exact Set.disjoint_left.mp (hpw (hP_eq ▸ hR₁_spec.1) hR₀_mem hne) (hg_eq ▸ hR₁_spec.2) hg_mem
  dsimp only [canonicalRect]; rw [dite_eq_left hex, dite_eq_left hR_ex]
  dsimp only [h', g'] at hR₁_eq
  ext i <;> dsimp only <;>
    rw [hR₁_eq, ← show g' = Classical.choose (Classical.choose_spec hex) from rfl, hg_eq]

private lemma exists_canonicalOwner_rect_of {m n H d : ℕ} (hd : 1 ≤ d)
    (ι : (Fin m → ℤ) →+ (Fin n → ℤ))
    {M : Set (addFreePart Bool (Fin n → ℤ))}
    {X : Fin H → Set (addFreePart Bool (Fin n → ℤ))}
    (decX : ∀ j : Fin H, DecidablePred (· ∈ X j))
    (hM_sep : IsSubgroupLInfSeparated ι (subgroupMarkerSep m d) M)
    (hM_cov : IsSubgroupLInfCovering ι (subgroupMarkerSep m d) M)
    (hX_sub : ∀ j, X j ⊆ M) (hX_disj : Pairwise fun j₁ j₂ ↦ Disjoint (X j₁) (X j₂))
    (hX_union : (⋃ j : Fin H, X j) = M)
    (hX_sep : ∀ j, IsSubgroupLInfSeparated ι (9 * subgroupMarkerSep m d) (X j))
    (z : addFreePart Bool (Fin n → ℤ)) :
    let Rsep := subgroupMarkerSep m d
    ∃ (h : Fin H) (g : Fin m → ℤ) (R₀ : Combinatorics.Grid.GenIntRect m),
      HasCanonicalOwner ι Rsep (d ^ 2) X decX z h g ∧
      R₀ ∈ rectPartitionFrom d (boxRec ι Rsep (d ^ 2) X decX h.val (freeShift (ι g) z))
        (shiftedBoxes ι Rsep (d ^ 2) X decX h (freeShift (ι g) z)) ∧
      (-g) ∈ R₀.toSet ∧
      canonicalRect ι Rsep d X decX z =
        ⟨fun i ↦ R₀.lower i + g i, fun i ↦ R₀.upper i + g i,
          fun i ↦ by have hle := R₀.le i; omega⟩ := by
  obtain ⟨h, g, ho⟩ := exists_hasCanonicalOwner hd ι decX hM_sep hM_cov hX_sub hX_disj hX_union z
  have hmem := (hasCanonicalOwner_iff_mem_rectPartition hd ι decX hM_sep hX_sub hX_disj hX_sep
    z h g).mp ho
  obtain ⟨R₀, hR₀_mem, hg_mem⟩ := Set.mem_iUnion₂.mp hmem.2.2
  exact ⟨h, g, R₀, ho, hR₀_mem, hg_mem,
    canonicalRect_eq_of_mem hd ι decX hM_sep hX_sub hX_disj hX_sep ho hR₀_mem hg_mem⟩

private lemma isLocallyConstant_canonicalRect {m n H d : ℕ} (hd : 1 ≤ d)
    (ι : (Fin m → ℤ) →+ (Fin n → ℤ))
    {M : Set (addFreePart Bool (Fin n → ℤ))}
    {X : Fin H → Set (addFreePart Bool (Fin n → ℤ))}
    (decX : ∀ j : Fin H, DecidablePred (· ∈ X j)) (hX_clop : ∀ j, IsClopen (X j))
    (hM_sep : IsSubgroupLInfSeparated ι (subgroupMarkerSep m d) M)
    (hM_cov : IsSubgroupLInfCovering ι (subgroupMarkerSep m d) M)
    (hX_sub : ∀ j, X j ⊆ M) (hX_disj : Pairwise fun j₁ j₂ ↦ Disjoint (X j₁) (X j₂))
    (hX_union : (⋃ j : Fin H, X j) = M)
    (hX_sep : ∀ j, IsSubgroupLInfSeparated ι (9 * subgroupMarkerSep m d) (X j)) :
    IsLocallyConstant (canonicalRect ι (subgroupMarkerSep m d) d X decX) := by
  rw [IsLocallyConstant.iff_exists_open]; intro z₀
  let Rsep := subgroupMarkerSep m d
  obtain ⟨h, g, R₀, ho₀, hR₀_mem₀, hg_mem₀, hcanon₀⟩ :=
    exists_canonicalOwner_rect_of hd ι decX hM_sep hM_cov hX_sub hX_disj hX_union hX_sep z₀
  let pairs₁ := (supBallFinset m (2 * Rsep)) ×ˢ (Finset.univ : Finset (Fin H))
  let pairs₂ := (supBallFinset m (4 * Rsep)) ×ˢ (Finset.univ : Finset (Fin H))
  have hbox_lc : ∀ (S : Finset ((Fin m → ℤ) × Fin H)), ∀ p ∈ S,
      IsLocallyConstant (boxRec ι Rsep (d ^ 2) X decX p.2.val) :=
    fun _ _ _ ↦ isLocallyConstant_boxRec ι Rsep (d ^ 2) decX hX_clop _
  obtain ⟨U₁, hU₁o, hz₀₁, hU₁⟩ := exists_open_agree_pairs ι hX_clop pairs₁ (hbox_lc pairs₁) z₀
  obtain ⟨U₂, hU₂o, hz₀₂, hU₂⟩ :=
    exists_open_agree_pairs ι hX_clop pairs₂ (hbox_lc pairs₂) (freeShift (ι g) z₀)
  refine ⟨U₁ ∩ freeShift (ι g) ⁻¹' U₂, hU₁o.inter (hU₂o.preimage (continuous_freeShift _)),
    ⟨hz₀₁, hz₀₂⟩, fun z hz ↦ ?_⟩
  have hagree₁ : ∀ (g' : Fin m → ℤ) (j : Fin H), g' ∈ supBallFinset m (2 * Rsep) →
      (freeShift (ι g') z ∈ X j ↔ freeShift (ι g') z₀ ∈ X j) ∧
      boxRec ι Rsep (d ^ 2) X decX j.val (freeShift (ι g') z) =
        boxRec ι Rsep (d ^ 2) X decX j.val (freeShift (ι g') z₀) :=
    fun g' j hg' ↦ hU₁ z hz.1 (g', j) (Finset.mem_product.mpr ⟨hg', Finset.mem_univ _⟩)
  have hoz : HasCanonicalOwner ι Rsep (d ^ 2) X decX z h g := by
    have hg_ag := hagree₁ g h ho₀.1
    refine ⟨ho₀.1, hg_ag.1.mpr ho₀.2.1, hg_ag.2 ▸ ho₀.2.2.1, fun j hjlt g' hg'B hg'x hg'box ↦ ?_⟩
    have hj_ag := hagree₁ g' j hg'B
    exact ho₀.2.2.2 j hjlt g' hg'B (hj_ag.1.mp hg'x) (hj_ag.2 ▸ hg'box)
  have hshift_eq : shiftedBoxes ι Rsep (d ^ 2) X decX h (freeShift (ι g) z) =
      shiftedBoxes ι Rsep (d ^ 2) X decX h (freeShift (ι g) z₀) :=
    Finset.biUnion_congr rfl fun g₀ hg₀ ↦ Finset.biUnion_congr rfl fun j _ ↦ by
      have hsp := hU₂ (freeShift (ι g) z) hz.2 (g₀, j)
        (Finset.mem_product.mpr ⟨hg₀, Finset.mem_univ _⟩)
      simp only [hsp.1, hsp.2]
  have hR₀_memz : R₀ ∈ rectPartitionFrom d (boxRec ι Rsep (d ^ 2) X decX h.val (freeShift (ι g) z))
      (shiftedBoxes ι Rsep (d ^ 2) X decX h (freeShift (ι g) z)) := by
    rw [(hagree₁ g h ho₀.1).2, hshift_eq]; exact hR₀_mem₀
  exact (canonicalRect_eq_of_mem hd ι decX hM_sep hX_sub hX_disj hX_sep hoz hR₀_memz hg_mem₀).trans
    hcanon₀.symm

end SubgroupBoxAndRegionConstruction

section MainTheorems

private lemma isClosed_and_slice_clopen_of_subgroup_region_map {m n d : ℕ}
    {ι : (Fin m → ℤ) →+ (Fin n → ℤ)} (hι : Function.Injective ι)
    {reg : addFreePart Bool (Fin n → ℤ) → Combinatorics.Grid.GenIntRect m}
    (hlc : IsLocallyConstant reg)
    (hside : ∀ x (i : Fin m), (reg x).sideCard i = d ∨ (reg x).sideCard i = d + 1)
    (hzero : ∀ x, (0 : Fin m → ℤ) ∈ (reg x).toSet) :
    IsClosed {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) |
      ∃ g ∈ (reg p.1).toSet, freeShift (ι g) p.1 = p.2} ∧
    ∀ h : Fin n → ℤ, IsClopen {x : addFreePart Bool (Fin n → ℤ) |
      ∃ g ∈ (reg x).toSet, freeShift (ι g) x = freeShift h x} := by
  classical
  let boxPair := (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(d : ℤ)) 0) ×ˢ
    (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 0 (d : ℤ))
  let possibleRects : Finset (Combinatorics.Grid.GenIntRect m) :=
    boxPair.image fun p ↦ ⟨fun i ↦ min (p.1 i) 0, fun i ↦ max (p.2 i) 0,
      fun i ↦ (min_le_right _ _).trans (le_max_right _ _)⟩
  have hreg_mem : ∀ x, reg x ∈ possibleRects := fun x ↦ by
    rw [Finset.mem_image]
    have hbd : ∀ i : Fin m, -(d : ℤ) ≤ (reg x).lower i ∧ (reg x).lower i ≤ 0 ∧
        0 ≤ (reg x).upper i ∧ (reg x).upper i ≤ (d : ℤ) := fun i ↦ by
      have h0 := hzero x i; have hs := hside x i
      rw [Combinatorics.Grid.GenIntRect.sideCard_def] at hs
      dsimp only [Pi.zero_apply] at h0; have hle := (reg x).le i; omega
    refine ⟨((reg x).lower, (reg x).upper), Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨(hbd i).1, (hbd i).2.1⟩,
       Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨(hbd i).2.2.1, (hbd i).2.2.2⟩⟩, ?_⟩
    ext i
    · exact min_eq_left (hbd i).2.1
    · exact max_eq_left (hbd i).2.2.1
  have hset_eq : {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) |
      ∃ g ∈ (reg p.1).toSet, freeShift (ι g) p.1 = p.2} =
      ⋃ R ∈ possibleRects, ⋃ g ∈ R.toFinset,
        ((reg ⁻¹' {R}) ×ˢ Set.univ) ∩ {p | freeShift (ι g) p.1 = p.2} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Set.mem_inter_iff,
      Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, and_true,
      Combinatorics.Grid.GenIntRect.mem_toFinset]
    exact ⟨fun ⟨g, hg, hxy⟩ ↦ ⟨reg x, hreg_mem x, g, hg, rfl, hxy⟩,
      fun ⟨R, _, g, hg, hRx, hxy⟩ ↦ ⟨g, hRx ▸ hg, hxy⟩⟩
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [hset_eq]
    exact possibleRects.finite_toSet.isClosed_biUnion fun R _ ↦
      R.toFinset.finite_toSet.isClosed_biUnion fun g _ ↦ IsClosed.inter
        ((hlc.isClosed_fiber R).prod isClosed_univ)
        (isClosed_eq ((continuous_freeShift (ι g)).comp continuous_fst) continuous_snd)
  · by_cases hmem : ∃ g₀ : Fin m → ℤ, ι g₀ = h
    · rcases hmem with ⟨g₀, rfl⟩
      have heq : {x : addFreePart Bool (Fin n → ℤ) |
          ∃ g ∈ (reg x).toSet, freeShift (ι g) x = freeShift (ι g₀) x} =
          reg ⁻¹' {R : Combinatorics.Grid.GenIntRect m | g₀ ∈ R.toSet} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        exact ⟨fun ⟨g, hg, hfg⟩ ↦ (hι (freeShift_eq_iff_eq.mp hfg)) ▸ hg,
          fun hg ↦ ⟨g₀, hg, rfl⟩⟩
      rw [heq]; refine ⟨?_, hlc _⟩
      rw [← isOpen_compl_iff, ← Set.preimage_compl]; exact hlc _
    · have hemp : {x : addFreePart Bool (Fin n → ℤ) |
          ∃ g ∈ (reg x).toSet, freeShift (ι g) x = freeShift h x} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        exact fun g ⟨_, hfg⟩ ↦ hmem ⟨g, freeShift_eq_iff_eq.mp hfg⟩
      rw [hemp]; exact isClopen_empty

/-- **Subgroup Marker Regions Map (Side-Cardinality Formulation)**: for any injective homomorphism
$\iota : (\mathrm{Fin}\,m \to \mathbb{Z}) \to+ (\mathrm{Fin}\,n \to \mathbb{Z})$ and $d \ge 1$,
there exists a locally constant, $\iota$-shift-equivariant map
`reg : addFreePart Bool (Fin n → ℤ) → Combinatorics.Grid.GenIntRect m` whose rectangles have side
cardinalities in $\{d, d + 1\}$, contain $0$, and induce a closed, shift-wise clopen
$\iota$-orbit subequivalence relation on $F(2^{\mathbb{Z}^n})$. -/
theorem exists_clopen_subgroup_rect_region_map {m n : ℕ}
    (ι : (Fin m → ℤ) →+ (Fin n → ℤ)) (hι : Function.Injective ι) (d : ℕ) (hd : 1 ≤ d) :
    ∃ reg : addFreePart Bool (Fin n → ℤ) → Combinatorics.Grid.GenIntRect m,
      IsLocallyConstant reg ∧
      (∀ x : addFreePart Bool (Fin n → ℤ), ∀ i : Fin m,
        (reg x).sideCard i = d ∨ (reg x).sideCard i = d + 1) ∧
      (∀ x : addFreePart Bool (Fin n → ℤ), (0 : Fin m → ℤ) ∈ (reg x).toSet) ∧
      (∀ x : addFreePart Bool (Fin n → ℤ), ∀ g ∈ (reg x).toSet,
        (reg (freeShift (ι g) x)).lower = (reg x).lower - g ∧
        (reg (freeShift (ι g) x)).upper = (reg x).upper - g) ∧
      Equivalence (fun x y : addFreePart Bool (Fin n → ℤ) ↦
        ∃ g ∈ (reg x).toSet, freeShift (ι g) x = y) ∧
      IsClosed {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) |
        ∃ g ∈ (reg p.1).toSet, freeShift (ι g) p.1 = p.2} ∧
      (∀ h : Fin n → ℤ, IsClopen {x : addFreePart Bool (Fin n → ℤ) |
        ∃ g ∈ (reg x).toSet, freeShift (ι g) x = freeShift h x}) := by
  classical
  let Rsep := subgroupMarkerSep m d
  have hR : 1 ≤ Rsep := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨M, hM_clop, hM_sep, hM_cov⟩ := exists_clopen_subgroupLInfMarker ι hι hR
  obtain ⟨M₉, hM9_clop, hM9_sep, hM9_cov⟩ :=
    exists_clopen_subgroupLInfMarker ι hι (d := 9 * Rsep) (by omega)
  obtain ⟨H, X, hX_clop, hX_sub, hX_disj, hX_union, hX_sep⟩ :=
    exists_clopen_subgroupLInfPartition (d := 9 * Rsep) (by omega)
      ⟨hM9_clop, hM9_sep, hM9_cov⟩ hM_clop
  let decX : ∀ j : Fin H, DecidablePred (· ∈ X j) := fun _ _ ↦ Classical.propDecidable _
  let reg := canonicalRect ι Rsep d X decX
  have hlc : IsLocallyConstant reg :=
    isLocallyConstant_canonicalRect hd ι decX hX_clop hM_sep hM_cov hX_sub hX_disj hX_union hX_sep
  have hside : ∀ x i, (reg x).sideCard i = d ∨ (reg x).sideCard i = d + 1 := fun x i ↦ by
    obtain ⟨h, g, R₀, _, hR₀_mem, _, hcanon⟩ :=
      exists_canonicalOwner_rect_of hd ι decX hM_sep hM_cov hX_sub hX_disj hX_union hX_sep x
    have hR₀_side := (rectPartitionFrom_spec hd (shiftedBoxes_pts_sep hd ι decX hM_sep hX_sub
      hX_disj hX_sep h (freeShift (ι g) x))).1 R₀ hR₀_mem i
    dsimp only [reg]; rw [hcanon, Combinatorics.Grid.GenIntRect.sideCard_def]
    simpa [Combinatorics.Grid.GenIntRect.sideCard_def] using hR₀_side
  have hzero : ∀ x, (0 : Fin m → ℤ) ∈ (reg x).toSet := fun x ↦ by
    obtain ⟨_, g, R₀, _, _, hg_mem, hcanon⟩ :=
      exists_canonicalOwner_rect_of hd ι decX hM_sep hM_cov hX_sub hX_disj hX_union hX_sep x
    dsimp only [reg]; rw [hcanon]; intro i
    have hi := hg_mem i; dsimp only [Pi.zero_apply, Pi.neg_apply] at hi ⊢; omega
  have hshift : ∀ x, ∀ k ∈ (reg x).toSet,
      (reg (freeShift (ι k) x)).lower = (reg x).lower - k ∧
      (reg (freeShift (ι k) x)).upper = (reg x).upper - k := fun x k hk ↦ by
    obtain ⟨h, g, R₀, ho, hR₀_mem, _, hcanon⟩ :=
      exists_canonicalOwner_rect_of hd ι decX hM_sep hM_cov hX_sub hX_disj hX_union hX_sep x
    dsimp only [reg] at hk ⊢; rw [hcanon] at hk ⊢
    have hk_R₀ : k - g ∈ R₀.toSet := fun i ↦ by
      have hki := hk i; dsimp only [Pi.sub_apply] at hki ⊢; omega
    let g' := g - k
    have hshift_eq : freeShift (ι g') (freeShift (ι k) x) = freeShift (ι g) x := by
      rw [← freeShift_add, ← map_add, sub_add_cancel]
    have hbox_sub : R₀.toSet ⊆ (boxRec ι Rsep (d ^ 2) X decX h.val (freeShift (ι g) x)).toSet :=
      fun v hv ↦ ((rectPartitionFrom_spec hd (shiftedBoxes_pts_sep hd ι decX hM_sep hX_sub
        hX_disj hX_sep h (freeShift (ι g) x))).2.2 ▸ Set.mem_iUnion₂.mpr ⟨R₀, hR₀_mem, hv⟩).1
    have hg'_B : g' ∈ supBallFinset m (2 * Rsep) := by
      rw [mem_supBallFinset_iff, intVecSupNorm_le_iff]; intro i
      have hki := hbox_sub hk_R₀ i
      have hspec := boxRec_spec hd ι decX hM_sep hX_sub hX_disj h.val (freeShift (ι g) x) i
      have h1 := hspec.1.1; have h2 := hspec.2.1.2
      dsimp only [Rsep, g', Pi.sub_apply] at hki ⊢; omega
    have hng'_mem : -g' ∈ ⋃ R ∈ rectPartitionFrom d
        (boxRec ι Rsep (d ^ 2) X decX h.val (freeShift (ι g') (freeShift (ι k) x)))
        (shiftedBoxes ι Rsep (d ^ 2) X decX h (freeShift (ι g') (freeShift (ι k) x))),
        R.toSet := by
      rw [hshift_eq]; exact Set.mem_iUnion₂.mpr ⟨R₀, hR₀_mem, by simpa [g'] using hk_R₀⟩
    have ho' : HasCanonicalOwner ι Rsep (d ^ 2) X decX (freeShift (ι k) x) h g' :=
      (hasCanonicalOwner_iff_mem_rectPartition hd ι decX hM_sep hX_sub hX_disj hX_sep
        (freeShift (ι k) x) h g').mpr ⟨hg'_B, hshift_eq.symm ▸ ho.2.1, hng'_mem⟩
    have hcanon' := canonicalRect_eq_of_mem hd ι decX hM_sep hX_sub hX_disj hX_sep ho'
      (by rwa [hshift_eq]) (by simpa [g'] using hk_R₀)
    rw [hcanon']; refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;>
    · dsimp only [g', Pi.sub_apply]; omega
  have hequiv : Equivalence (fun x y : addFreePart Bool (Fin n → ℤ) ↦
      ∃ g ∈ (reg x).toSet, freeShift (ι g) x = y) := by
    refine ⟨fun x ↦ ⟨0, hzero x, by rw [map_zero, freeShift_zero]⟩, ?_, ?_⟩
    · rintro x y ⟨g, hg, rfl⟩
      have hs := hshift x g hg
      refine ⟨-g, fun i ↦ ?_, by rw [map_neg, freeShift_neg_add]⟩
      have h0i := hzero x i; have hlo := congr_fun hs.1 i; have hhi := congr_fun hs.2 i
      dsimp only [Pi.neg_apply, Pi.sub_apply, Pi.zero_apply] at h0i hlo hhi ⊢; omega
    · rintro x y z ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
      have hs := hshift x g₁ hg₁
      refine ⟨g₂ + g₁, fun i ↦ ?_, by rw [map_add, freeShift_add]⟩
      have hg₂i := hg₂ i; have hlo := congr_fun hs.1 i; have hhi := congr_fun hs.2 i
      dsimp only [Pi.add_apply, Pi.sub_apply] at hg₂i hlo hhi ⊢; omega
  obtain ⟨hclosed, hslice⟩ := isClosed_and_slice_clopen_of_subgroup_region_map hι hlc hside hzero
  exact ⟨reg, hlc, hside, hzero, hshift, hequiv, hclosed, hslice⟩

/-- **Subgroup Marker Regions Map (Side-Length Formulation)**: for any injective homomorphism
$\iota : (\mathrm{Fin}\,m \to \mathbb{Z}) \to+ (\mathrm{Fin}\,n \to \mathbb{Z})$ and any
$d : \mathbb{N}$, there exists a locally constant, $\iota$-shift-equivariant marker region map
`reg : addFreePart Bool (Fin n → ℤ) → Combinatorics.Grid.GenIntRect m` with side lengths
`(reg x).sideLen i` in $\{d, d + 1\}$. -/
theorem exists_clopen_subgroup_rect_region_map_sideLen {m n : ℕ}
    (ι : (Fin m → ℤ) →+ (Fin n → ℤ)) (hι : Function.Injective ι) (d : ℕ) :
    ∃ reg : addFreePart Bool (Fin n → ℤ) → Combinatorics.Grid.GenIntRect m,
      IsLocallyConstant reg ∧
      (∀ x : addFreePart Bool (Fin n → ℤ), ∀ i : Fin m,
        (reg x).sideLen i = d ∨ (reg x).sideLen i = d + 1) ∧
      (∀ x : addFreePart Bool (Fin n → ℤ), (0 : Fin m → ℤ) ∈ (reg x).toSet) ∧
      (∀ x : addFreePart Bool (Fin n → ℤ), ∀ g ∈ (reg x).toSet,
        (reg (freeShift (ι g) x)).lower = (reg x).lower - g ∧
        (reg (freeShift (ι g) x)).upper = (reg x).upper - g) ∧
      Equivalence (fun x y : addFreePart Bool (Fin n → ℤ) ↦
        ∃ g ∈ (reg x).toSet, freeShift (ι g) x = y) ∧
      IsClosed {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) |
        ∃ g ∈ (reg p.1).toSet, freeShift (ι g) p.1 = p.2} ∧
      (∀ h : Fin n → ℤ, IsClopen {x : addFreePart Bool (Fin n → ℤ) |
        ∃ g ∈ (reg x).toSet, freeShift (ι g) x = freeShift h x}) := by
  obtain ⟨reg, hlc, hside, hzero, hshift, hequiv, hclosed, hslice⟩ :=
    exists_clopen_subgroup_rect_region_map ι hι (d + 1) (Nat.le_add_left 1 d)
  refine ⟨reg, hlc, fun x i ↦ ?_, hzero, hshift, hequiv, hclosed, hslice⟩
  have hlen := (reg x).sideCard_eq_sideLen_add_one i
  rcases hside x i with h1 | h2 <;> [left; right] <;> omega

/-- If every vertical slice $\{x \in X \mid R\,x\,y\}$ is clopen and $Y$ has the discrete
topology, then $\{(x, y) \in X \times Y \mid R\,x\,y\}$ is clopen in the product topology. -/
theorem isClopen_prod_discrete_of_slice_clopen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [DiscreteTopology Y] {R : X → Y → Prop}
    (hR : ∀ y : Y, IsClopen {x : X | R x y}) :
    IsClopen {p : X × Y | R p.1 p.2} := by
  have hopen : ∀ (Q : X → Y → Prop), (∀ y : Y, IsOpen {x : X | Q x y}) →
      IsOpen {p : X × Y | Q p.1 p.2} := fun Q hQ ↦ by
    have heq : {p : X × Y | Q p.1 p.2} = ⋃ y : Y, {x : X | Q x y} ×ˢ {y} := by
      ext ⟨x, y⟩; simp
    rw [heq]; exact isOpen_iUnion fun y ↦ (hQ y).prod (isOpen_discrete {y})
  refine ⟨?_, hopen R fun y ↦ (hR y).isOpen⟩
  rw [← isOpen_compl_iff]
  exact hopen (fun x y ↦ ¬ R x y) fun y ↦ (hR y).isClosed.isOpen_compl

/-- **Subgroup Marker Regions Equivalence Relation (Side-Length Formulation)**: for any injective
homomorphism $\iota : (\mathrm{Fin}\,m \to \mathbb{Z}) \to+ (\mathrm{Fin}\,n \to \mathbb{Z})$ and
$d : \mathbb{N}$, there exists a closed, shift-wise and discrete-product clopen subequivalence
relation $E$ of the $\iota$-orbit equivalence relation on $F(2^{\mathbb{Z}^n})$ whose classes are
$m$-dimensional generalized integer rectangles with side lengths in $\{d, d + 1\}$. -/
theorem exists_clopen_subgroup_rect_equivalence_sideLen {m n : ℕ}
    (ι : (Fin m → ℤ) →+ (Fin n → ℤ)) (hι : Function.Injective ι) (d : ℕ) :
    ∃ E : addFreePart Bool (Fin n → ℤ) → addFreePart Bool (Fin n → ℤ) → Prop,
      Equivalence E ∧
      IsClosed {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) | E p.1 p.2} ∧
      IsClopen {p : addFreePart Bool (Fin n → ℤ) × (Fin n → ℤ) | E p.1 (freeShift p.2 p.1)} ∧
      (∀ h : Fin n → ℤ, IsClopen {x : addFreePart Bool (Fin n → ℤ) | E x (freeShift h x)}) ∧
      (∀ x y : addFreePart Bool (Fin n → ℤ), E x y → ∃ g : Fin m → ℤ, freeShift (ι g) x = y) ∧
      ∀ x : addFreePart Bool (Fin n → ℤ),
        ∃ R : Combinatorics.Grid.GenIntRect m,
          (∀ i : Fin m, R.sideLen i = d ∨ R.sideLen i = d + 1) ∧
          (0 : Fin m → ℤ) ∈ R.toSet ∧
          ∀ g : Fin m → ℤ, E x (freeShift (ι g) x) ↔ g ∈ R.toSet := by
  obtain ⟨reg, _, hside, hzero, _, hequiv, hclosed, hslice⟩ :=
    exists_clopen_subgroup_rect_region_map_sideLen ι hι d
  refine ⟨fun x y ↦ ∃ g ∈ (reg x).toSet, freeShift (ι g) x = y, hequiv, hclosed,
    isClopen_prod_discrete_of_slice_clopen hslice, hslice,
    fun x y ⟨g, _, hxy⟩ ↦ ⟨g, hxy⟩, fun x ↦ ⟨reg x, hside x, hzero x, fun g ↦
      ⟨fun ⟨g', hg', hfg⟩ ↦ (hι (freeShift_eq_iff_eq.mp hfg)) ▸ hg', fun hg ↦ ⟨g, hg, rfl⟩⟩⟩⟩

/-- **Linearly Independent Generating-Set Marker Regions Map**: for any finite symmetric $0$-free
linearly independent subset $S \subseteq \mathbb{Z}^n$ of cardinality $2m$ and any $d : \mathbb{N}$,
there exist a basis tuple $e : \mathrm{Fin}\,m \to (\mathrm{Fin}\,n \to \mathbb{Z})$ generating
`AddSubgroup.closure` $S$ with injective `Descriptive.linIndepVecHom` $e$ and a locally constant,
shift-equivariant marker region map `reg` on $F(2^{\mathbb{Z}^n})$ with side lengths in
$\{d, d + 1\}$. -/
theorem exists_clopen_linIndep_rect_region_map {n m : ℕ} {S : Finset (Fin n → ℤ)}
    (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S)
    (hLin : AddSubgroup.IsLinIndepSymm (S : Set (Fin n → ℤ)))
    (hcard : S.card = 2 * m) (d : ℕ) :
    ∃ e : Fin m → (Fin n → ℤ),
      Function.Injective e ∧
      (∀ i : Fin m, e i ∈ S) ∧
      (∀ s : Fin n → ℤ, s ∈ S ↔ ∃ i : Fin m, s = e i ∨ s = -e i) ∧
      Function.Injective (linIndepVecHom e) ∧
      (AddSubgroup.closure (S : Set (Fin n → ℤ)) : Set (Fin n → ℤ)) =
        Set.range (linIndepVecHom e) ∧
      ∃ reg : addFreePart Bool (Fin n → ℤ) → Combinatorics.Grid.GenIntRect m,
        IsLocallyConstant reg ∧
        (∀ x : addFreePart Bool (Fin n → ℤ), ∀ i : Fin m,
          (reg x).sideLen i = d ∨ (reg x).sideLen i = d + 1) ∧
        (∀ x : addFreePart Bool (Fin n → ℤ), (0 : Fin m → ℤ) ∈ (reg x).toSet) ∧
        (∀ x : addFreePart Bool (Fin n → ℤ), ∀ g ∈ (reg x).toSet,
          (reg (freeShift (linIndepVecHom e g) x)).lower = (reg x).lower - g ∧
          (reg (freeShift (linIndepVecHom e g) x)).upper = (reg x).upper - g) ∧
        Equivalence (fun x y : addFreePart Bool (Fin n → ℤ) ↦
          ∃ g ∈ (reg x).toSet, freeShift (linIndepVecHom e g) x = y) ∧
        IsClosed {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) |
          ∃ g ∈ (reg p.1).toSet, freeShift (linIndepVecHom e g) p.1 = p.2} ∧
        (∀ h : Fin n → ℤ, IsClopen {x : addFreePart Bool (Fin n → ℤ) |
          ∃ g ∈ (reg x).toSet, freeShift (linIndepVecHom e g) x = freeShift h x}) := by
  obtain ⟨m', _, e, he_inj, he_mem, hS_iff, hcard', hhom_inj, hrange⟩ :=
    exists_basis_of_isLinIndepSymm hSymm h0 hLin
  have hm : m' = m := by omega
  subst hm
  exact ⟨e, he_inj, he_mem, hS_iff, hhom_inj, hrange,
    exists_clopen_subgroup_rect_region_map_sideLen (linIndepVecHom e) hhom_inj d⟩

end MainTheorems

section Witnesses

/-- Concrete non-vacuity witness: for $m = 1, n = 2$, $\iota(a) = (2a, 0)$, and $d = 2$,
`Descriptive.exists_clopen_subgroup_rect_region_map` produces a locally constant,
$\iota$-shift-equivariant region map on $F(2^{\mathbb{Z}^2})$ exhibiting both a nonzero member
and a non-member in a marker region. -/
theorem exists_clopen_subgroup_rect_region_map_witness :
    let ι : (Fin 1 → ℤ) →+ (Fin 2 → ℤ) :=
      { toFun := fun a ↦ ![2 * a 0, 0]
        map_zero' := by ext i; fin_cases i <;> simp
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp [mul_add] }
    ∃ reg : addFreePart Bool (Fin 2 → ℤ) → Combinatorics.Grid.GenIntRect 1,
      IsLocallyConstant reg ∧
      (∀ x : addFreePart Bool (Fin 2 → ℤ), ∀ i : Fin 1,
        (reg x).sideCard i = 2 ∨ (reg x).sideCard i = 3) ∧
      (∀ x : addFreePart Bool (Fin 2 → ℤ), (0 : Fin 1 → ℤ) ∈ (reg x).toSet) ∧
      (∀ x : addFreePart Bool (Fin 2 → ℤ), ∀ g ∈ (reg x).toSet,
        (reg (freeShift (ι g) x)).lower = (reg x).lower - g ∧
        (reg (freeShift (ι g) x)).upper = (reg x).upper - g) ∧
      ∃ x : addFreePart Bool (Fin 2 → ℤ),
        (∃ g : Fin 1 → ℤ, g ≠ 0 ∧ g ∈ (reg x).toSet) ∧
        (∃ g : Fin 1 → ℤ, g ∉ (reg x).toSet) := by
  intro ι
  have hι : Function.Injective ι := fun a b hab ↦ by
    have h0 : 2 * a 0 = 2 * b 0 := congr_fun hab 0
    ext i; rw [Fin.eq_zero i]; omega
  obtain ⟨reg, hlc, hside, hzero, hshift, _, _, _⟩ :=
    exists_clopen_subgroup_rect_region_map ι hι 2 (by decide)
  have hnt : Nontrivial (addFreePart Bool (Fin 2 → ℤ)) := nontrivial_addFreePart_bool_intVec 2
  obtain ⟨x⟩ := (inferInstance : Nonempty (addFreePart Bool (Fin 2 → ℤ)))
  have hcard := hside x 0
  have h0i := hzero x 0; dsimp only [Pi.zero_apply] at h0i
  have hlt : (reg x).lower 0 < (reg x).upper 0 := by
    rw [Combinatorics.Grid.GenIntRect.sideCard_def] at hcard; have hle := (reg x).le 0; omega
  let t : ℤ := if (reg x).lower 0 < 0 then (reg x).lower 0 else (reg x).upper 0
  have ht_ne : t ≠ 0 := by dsimp only [t]; split_ifs <;> omega
  let g₁ : Fin 1 → ℤ := fun _ ↦ t
  have hg₁_ne : g₁ ≠ 0 := fun heq ↦ ht_ne (congr_fun heq 0)
  have hg₁_mem : g₁ ∈ (reg x).toSet := fun i ↦ by
    fin_cases i; dsimp only [g₁, t]; split_ifs
    · exact ⟨le_rfl, (reg x).le 0⟩
    · exact ⟨(reg x).le 0, le_rfl⟩
  let g₂ : Fin 1 → ℤ := fun _ ↦ (reg x).upper 0 + 1
  have hg₂_notMem : g₂ ∉ (reg x).toSet := fun hmem ↦ by
    have hup := (hmem 0).2; dsimp only [g₂] at hup; omega
  exact ⟨reg, hlc, hside, hzero, hshift, x, ⟨g₁, hg₁_ne, hg₁_mem⟩, ⟨g₂, hg₂_notMem⟩⟩

end Witnesses

end Descriptive
