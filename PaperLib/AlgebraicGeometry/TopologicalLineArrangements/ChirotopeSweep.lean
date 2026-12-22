module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.ChirotopeOrder
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.WiringDiagram
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.WiringRealization

/-!
# Rank-3 Chirotope Sweep and Wiring Diagram Construction

This module proves the combinatorial core of the rank-`3` Folkman–Lawrence topological
representation theorem: every rank-`3` Grassmann–Plücker chirotope `χ₀` on `Fin (n + 1)` (`2 ≤ n`)
whose underlying matroid `χ₀.toMatroid` is simple admits a projective wiring diagram
`W : LineArrangement.WiringDiagram n`, a ground permutation `eL : Fin (n + 1) ≃ Fin (n + 1)`, and a
bijection `eH` from the hyperplanes of `χ₀.toMatroid` onto `W.VertexIndex` preserving point–line
incidence.

## Proof architecture

Starting from the acyclic reoriented and sorted chirotope provided by
`LineArrangement.normalizedSortedChirotope`, each wire `a : Fin n` carries a Grassmann–Plücker
strict total order `lineLt a` on the affine hyperplanes containing `a`. Maintaining a
downward-closed set `D` of swept affine hyperplanes and the induced vertical slot permutation
`perm`, the highest candidate wire `a*` whose next unswept hyperplane `H* = M(a*)` has `a*` as its
lowest wire satisfies a 5-element Grassmann–Plücker *Wedge Barrier* forcing `M(c) = H*` for every
`c ∈ H*`, whence `H*` forms a contiguous slot interval `[l, r]` whose reversal advances the sweep.

## Main declarations

- `LineArrangement.exists_wiringDiagram_of_simple_chirotope`: constructs `(W, eL, eH)` with exact
  point–line incidence for any simple rank-`3` chirotope on `Fin (n + 1)` (`2 ≤ n`).
- `LineArrangement.exists_wiringDiagram_vectorChirotope_id3`: concrete `Fin 3` non-vacuity witness.

## References

* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Matroid

namespace LineArrangement

section SweepConstruction

private lemma sign_eq_mul_of_prod_eq_one {a b x : SignType} (h : a * b * x = 1) :
    x = a * b := by decide +revert

private lemma sign_neg_case_h1 {sb sc sd : SignType} (h : sb * sc * sd = -1) :
    -sd * (sb * sc) = 1 := by decide +revert

private lemma sign_neg_case_h2 {sb sc sd : SignType} (h : sb * sc * sd = -1) :
    0 ≤ sc * sd * -sb := by decide +revert

private lemma sign_neg_case_end {sb sc sd x : SignType} (h : sb * sc * sd = -1)
    (hx : -sc * x = 1) : sb * sd * x = 1 := by decide +revert

private lemma sign_pos_case_h1 {sb sc sd : SignType} (h : sb * sc * sd = 1) :
    sb * (sc * sd) = 1 := by decide +revert

private lemma sign_pos_case_h2 {sb sc sd : SignType} (h : sb * sc * sd = 1) :
    0 ≤ sd * (sb * sc) := by decide +revert

private lemma sign_pos_case_end {sb sc sd x : SignType} (h : sb * sc * sd = 1)
    (hx : x * sc = 1) : sb * sd * x = 1 := by decide +revert

private lemma sign_pairOrder_congr {sb sb' sc sbc sb'c : SignType}
    (hb : sb ≠ 0) (hb' : sb' ≠ 0) (hgp : sb * sb'c = sbc * sb') :
    sb' * sc * sb'c = sb * sc * sbc := by decide +revert

private lemma sign_pairOrder_skew (sb sc sbc : SignType) :
    sc * sb * -sbc = -(sb * sc * sbc) := by decide +revert

private lemma sign_neg_of_mul_neg_eq_one {sq sqw : SignType} (h : sq * -sqw = 1) :
    sqw = -sq := by decide +revert

private lemma sign_neg_of_mul_neg1_mul_eq_one {sq sqw : SignType} (h : sq * -1 * sqw = 1) :
    sqw = -sq := by decide +revert

private lemma sign_eq_of_neg1_mul_neg_eq_one {sq sqw : SignType} (h : -1 * sq * -sqw = 1) :
    sqw = sq := by decide +revert

private lemma sign_eq_of_mul_eq_one {sq sqw : SignType} (h : sq * sqw = 1) :
    sqw = sq := by decide +revert

private lemma sign_neg_eq_one {s : SignType} (h : -s = 1) : s = -1 := by decide +revert

private lemma sign_mul_neg1_eq_one {s : SignType} (h : s * -1 = 1) : s = -1 := by decide +revert

private lemma sign_neg_eq_neg1 {s : SignType} (h : -s = -1) : s = 1 := by decide +revert

private lemma sign_neg_nonneg_of_nonpos {s : SignType} (h : s ≤ 0) :
    0 ≤ -s := by decide +revert

private lemma sign_one_mul_neg_nonneg_of_nonpos {s : SignType} (h : s ≤ 0) :
    0 ≤ 1 * -s := by decide +revert

/-- **Rank-3 Chirotope Sweep Theorem.**
Every rank-`3` Grassmann–Plücker chirotope `χ₀` on `Fin (n + 1)` (`2 ≤ n`) whose underlying matroid
`χ₀.toMatroid` is simple admits a projective wiring diagram `W : LineArrangement.WiringDiagram n`,
a ground permutation `eL : Fin (n + 1) ≃ Fin (n + 1)`, and a hyperplane-to-vertex bijection `eH`
matching point–line incidence. -/
theorem exists_wiringDiagram_of_simple_chirotope
    {n : ℕ} (hn : 2 ≤ n)
    (χ₀ : OrientedMatroid.Chirotope (Fin (n + 1)) 3)
    (hsimple₀ : χ₀.toMatroid.Simple) :
    ∃ (W : WiringDiagram n)
      (eL : Fin (n + 1) ≃ Fin (n + 1))
      (eH : ↥{H : Set (Fin (n + 1)) | χ₀.toMatroid.IsHyperplane H} ≃ W.VertexIndex),
      ∀ (x : Fin (n + 1))
        (H : ↥{H : Set (Fin (n + 1)) | χ₀.toMatroid.IsHyperplane H}),
        x ∈ H.val ↔
          match eH H with
          | Sum.inl t => ∃ i : Fin n, eL x = i.castSucc ∧ W.inEvent t i
          | Sum.inr s =>
              eL x = Fin.last n ∨ ∃ i : Fin n, eL x = i.castSucc ∧ W.slope i = s.val := by
  classical
  obtain ⟨χ, eL, bRef, hzero_iff, hsimple, hbRef, hpar_trans, hsl_congr, hsl_trans, hinit⟩ :=
    normalizedSortedChirotope hn χ₀ hsimple₀
  let g : Fin (n + 1) := Fin.last n
  let parG : Fin n → Fin n → Prop := fun i j ↦ chi3 χ i.castSucc j.castSucc g = 0
  let slopeLt : Fin n → Fin n → Prop := fun i j ↦ chi3 χ i.castSucc j.castSucc g = 1
  have hpar_refl : ∀ i, parG i i := fun i ↦ chi3_self01 χ i.castSucc g
  have hpar_symm : ∀ {i j}, parG i j → parG j i := fun {i j} h ↦ by
    dsimp only [parG] at h ⊢; rw [chi3_swap01, h, neg_zero]
  have hsl_congr_right : ∀ {u v v'}, parG v v' → slopeLt u v → slopeLt u v' := by
    intro u v v' hvv' huv
    rcases SignType.trichotomy (chi3 χ u.castSucc v'.castSucc g) with hneg | hz | hpos
    · exfalso
      have hv'u : slopeLt v' u := by dsimp only [slopeLt]; rw [chi3_swap01, hneg]; decide
      have hvu : slopeLt v u := hsl_congr v' v u (hpar_symm hvv') hv'u
      dsimp only [slopeLt] at huv hvu
      rw [chi3_swap01, huv] at hvu; exact absurd hvu (by decide)
    · exact absurd (hpar_trans u v' v hz (hpar_symm hvv')) (by rw [huv]; decide)
    · exact hpos
  let slope : Fin n → ℤ := fun i ↦
    -((Finset.univ.filter (fun j : Fin n ↦ slopeLt i j)).card : ℤ)
  have hslope_eq_iff : ∀ {i j : Fin n}, slope i = slope j ↔ parG i j := by
    intro i j
    refine ⟨fun heq ↦ ?_, fun hpij ↦ ?_⟩
    · have hcard : (Finset.univ.filter (fun k ↦ slopeLt i k)).card =
          (Finset.univ.filter (fun k ↦ slopeLt j k)).card := by
        dsimp only [slope] at heq; omega
      rcases SignType.trichotomy (chi3 χ i.castSucc j.castSucc g) with hneg | hz | hpos
      · exfalso
        have hji : slopeLt j i := by dsimp only [slopeLt]; rw [chi3_swap01, hneg]; decide
        have hlt : (Finset.univ.filter (fun k ↦ slopeLt i k)).card <
            (Finset.univ.filter (fun k ↦ slopeLt j k)).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨i, by simp [hji], by simp [slopeLt, chi3_self01]⟩
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            exact hsl_trans j i k hji hk
        omega
      · exact hz
      · exfalso
        have hij : slopeLt i j := hpos
        have hlt : (Finset.univ.filter (fun k ↦ slopeLt j k)).card <
            (Finset.univ.filter (fun k ↦ slopeLt i k)).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨j, by simp [hij], by simp [slopeLt, chi3_self01]⟩
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            exact hsl_trans i j k hij hk
        omega
    · have hEq : Finset.univ.filter (fun k ↦ slopeLt i k) =
          Finset.univ.filter (fun k ↦ slopeLt j k) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hsl_congr i j k hpij, hsl_congr j i k (hpar_symm hpij)⟩
      dsimp only [slope]
      rw [hEq]
  have hslope_antitone : Antitone slope := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · rcases (hinit i j).mp hlt with hji | ⟨hpij, -⟩
      · dsimp only [slope]
        have hsub : Finset.univ.filter (fun k ↦ slopeLt i k) ⊆
            Finset.univ.filter (fun k ↦ slopeLt j k) := fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact hsl_trans j i k hji hk
        have hle := Finset.card_le_card hsub
        omega
      · exact (hslope_eq_iff.mpr hpij).ge
  let affLine : Fin n → Fin n → Finset (Fin n) := fun i j ↦
    Finset.univ.filter (fun k : Fin n ↦ chi3 χ i.castSucc j.castSucc k.castSucc = 0)
  let affLines : Finset (Finset (Fin n)) :=
    ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ ¬ parG p.1 p.2)).image
      (fun p ↦ affLine p.1 p.2)
  have hmem_affLine_left : ∀ i j, i ∈ affLine i j := fun i j ↦ by
    simp [affLine, chi3_self02]
  have hmem_affLine_right : ∀ i j, j ∈ affLine i j := fun i j ↦ by
    simp [affLine, chi3_self12]
  have haffLine_comm : ∀ i j, affLine i j = affLine j i := fun i j ↦ by
    ext k; simp [affLine, chi3_swap01 χ j.castSucc i.castSucc k.castSucc]
  have haffLine_eq_of_mem : ∀ {i j u v : Fin n}, ¬ parG i j → u ≠ v →
      u ∈ affLine i j → v ∈ affLine i j → ¬ parG u v ∧ affLine u v = affLine i j := by
    intro i j u v hij huv hu hv
    have hij_ne : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_inj.mp h ▸ hpar_refl i)
    have huv_ne : u.castSucc ≠ v.castSucc := Fin.castSucc_inj.not.mpr huv
    have hu_ls : u.castSucc ∈ lineSet χ i.castSucc j.castSucc := by
      simpa [affLine, mem_lineSet_iff] using hu
    have hv_ls : v.castSucc ∈ lineSet χ i.castSucc j.castSucc := by
      simpa [affLine, mem_lineSet_iff] using hv
    have hls_eq := lineSet_eq_of_mem χ hsimple hij_ne huv_ne hu_ls hv_ls
    have hnot_par : ¬ parG u v := fun hpuv ↦
      hij (by simpa [parG, ← mem_lineSet_iff, hls_eq] using hpuv)
    refine ⟨hnot_par, ?_⟩
    ext k
    simp only [affLine, Finset.mem_filter, Finset.mem_univ, true_and, ← mem_lineSet_iff, hls_eq]
  have haffLines_spec : ∀ {H : Finset (Fin n)}, H ∈ affLines ↔
      ∃ i j : Fin n, ¬ parG i j ∧ H = affLine i j := by
    intro H
    simp only [affLines, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Prod.exists]
    exact ⟨fun ⟨i, j, hij, hEq⟩ ↦ ⟨i, j, hij, hEq.symm⟩,
      fun ⟨i, j, hij, hEq⟩ ↦ ⟨i, j, hij, hEq.symm⟩⟩
  have haffLines_nonempty : affLines.Nonempty :=
    ⟨affLine bRef ⟨0, by omega⟩, haffLines_spec.mpr ⟨bRef, ⟨0, by omega⟩, hbRef, rfl⟩⟩
  let pairOrder : Fin n → Fin n → Fin n → SignType := fun a b c ↦
    chi3 χ a.castSucc b.castSucc g * chi3 χ a.castSucc c.castSucc g *
      chi3 χ a.castSucc b.castSucc c.castSucc
  have hpairOrder_congr_left : ∀ {a b b' c : Fin n}, ¬ parG a b →
      b' ∈ affLine a b → b' ≠ a → pairOrder a b' c = pairOrder a b c := by
    intro a b b' c hab hb' hb'a
    obtain ⟨hab', -⟩ := haffLine_eq_of_mem hab hb'a.symm (hmem_affLine_left a b) hb'
    have hbb'a : chi3 χ b.castSucc b'.castSucc a.castSucc = 0 := by
      rw [chi3_rot χ a.castSucc b.castSucc b'.castSucc]
      simpa [affLine] using hb'
    have hgp := chi3_gp_zero χ b.castSucc b'.castSucc c.castSucc g a.castSucc hbb'a
    rw [chi3_rot χ a.castSucc b.castSucc g, chi3_rot χ a.castSucc b'.castSucc c.castSucc,
      chi3_rot χ a.castSucc b.castSucc c.castSucc, chi3_rot χ a.castSucc b'.castSucc g] at hgp
    dsimp only [pairOrder, parG] at hab hab' ⊢
    exact sign_pairOrder_congr hab hab' hgp
  have hpairOrder_skew : ∀ a b c : Fin n, pairOrder a c b = -pairOrder a b c := by
    intro a b c
    dsimp only [pairOrder]
    rw [chi3_swap12 χ a.castSucc b.castSucc c.castSucc]
    exact sign_pairOrder_skew _ _ _
  let lineLt : Fin n → Finset (Fin n) → Finset (Fin n) → Prop := fun a H₁ H₂ ↦
    H₁ ∈ affLines ∧ H₂ ∈ affLines ∧ a ∈ H₁ ∧ a ∈ H₂ ∧
      ∀ b ∈ H₁, b ≠ a → ∀ c ∈ H₂, c ≠ a → pairOrder a b c = 1
  have hex_other_mem : ∀ {H : Finset (Fin n)} {a : Fin n}, H ∈ affLines → a ∈ H →
      ∃ b ∈ H, b ≠ a ∧ ¬ parG a b ∧ H = affLine a b := by
    intro H a hH ha
    obtain ⟨i, j, hij, rfl⟩ := haffLines_spec.mp hH
    by_cases hai : a = i
    · subst hai
      have hja : j ≠ a := fun h ↦ hij (h ▸ hpar_refl j)
      exact ⟨j, hmem_affLine_right a j, hja, hij, rfl⟩
    · obtain ⟨hnot, heq⟩ := haffLine_eq_of_mem hij hai ha (hmem_affLine_left i j)
      exact ⟨i, hmem_affLine_left i j, Ne.symm hai, hnot, heq.symm⟩
  have hlineLt_iff_witness : ∀ {a b c : Fin n} {H₁ H₂ : Finset (Fin n)},
      H₁ ∈ affLines → H₂ ∈ affLines → a ∈ H₁ → a ∈ H₂ →
      b ∈ H₁ → b ≠ a → c ∈ H₂ → c ≠ a →
      (lineLt a H₁ H₂ ↔ pairOrder a b c = 1) := by
    intro a b c H₁ H₂ hH₁ hH₂ ha₁ ha₂ hb hba hc hca
    obtain ⟨_, _, _, hab, hH₁_eq⟩ := hex_other_mem hH₁ ha₁
    obtain ⟨_, _, _, hac, hH₂_eq⟩ := hex_other_mem hH₂ ha₂
    obtain ⟨hab0, hH₁_ab⟩ := haffLine_eq_of_mem hab hba.symm (hH₁_eq ▸ ha₁) (hH₁_eq ▸ hb)
    obtain ⟨hac0, hH₂_ac⟩ := haffLine_eq_of_mem hac hca.symm (hH₂_eq ▸ ha₂) (hH₂_eq ▸ hc)
    refine ⟨fun h ↦ h.2.2.2.2 b hb hba c hc hca, fun hp ↦ ⟨hH₁, hH₂, ha₁, ha₂, ?_⟩⟩
    intro b' hb' hb'a c' hc' hc'a
    have h1 : pairOrder a b' c' = pairOrder a b c' :=
      hpairOrder_congr_left hab0 (hH₁_ab.symm ▸ hH₁_eq ▸ hb') hb'a
    have h2 : pairOrder a b c' = -pairOrder a c' b := hpairOrder_skew a c' b
    have h3 : pairOrder a c' b = pairOrder a c b :=
      hpairOrder_congr_left hac0 (hH₂_ac.symm ▸ hH₂_eq ▸ hc') hc'a
    rw [h1, h2, h3, hpairOrder_skew, neg_neg, hp]
  have hlineLt_irrefl : ∀ a H, ¬ lineLt a H H := by
    rintro a H ⟨hH, -, ha, -, hall⟩
    obtain ⟨b, hb, hba, -, -⟩ := hex_other_mem hH ha
    have h := hall b hb hba b hb hba
    dsimp only [pairOrder] at h
    rw [chi3_self12, mul_zero] at h
    exact absurd h (by decide)
  have hlineLt_trich : ∀ {a : Fin n} {H₁ H₂ : Finset (Fin n)},
      H₁ ∈ affLines → H₂ ∈ affLines → a ∈ H₁ → a ∈ H₂ → H₁ ≠ H₂ →
      lineLt a H₁ H₂ ∨ lineLt a H₂ H₁ := by
    intro a H₁ H₂ hH₁ hH₂ ha₁ ha₂ hne
    obtain ⟨b, hb, hba, hab, hH₁_eq⟩ := hex_other_mem hH₁ ha₁
    obtain ⟨c, hc, hca, hac, hH₂_eq⟩ := hex_other_mem hH₂ ha₂
    rw [hlineLt_iff_witness hH₁ hH₂ ha₁ ha₂ hb hba hc hca,
      hlineLt_iff_witness hH₂ hH₁ ha₂ ha₁ hc hca hb hba]
    have hbc_ne : chi3 χ a.castSucc b.castSucc c.castSucc ≠ 0 := fun hz ↦ by
      have hc_in : c ∈ affLine a b := by simpa [affLine] using hz
      obtain ⟨-, heq⟩ := haffLine_eq_of_mem hab hca.symm (hmem_affLine_left a b) hc_in
      exact hne (hH₁_eq.trans (heq.symm.trans hH₂_eq.symm))
    have hp_ne : pairOrder a b c ≠ 0 := mul_ne_zero (mul_ne_zero hab hac) hbc_ne
    rcases SignType.trichotomy (pairOrder a b c) with hn | hz | hp
    · right; rw [hpairOrder_skew, hn]; decide
    · exact absurd hz hp_ne
    · left; exact hp
  have hlineLt_trans : ∀ {a : Fin n} {H₁ H₂ H₃ : Finset (Fin n)},
      lineLt a H₁ H₂ → lineLt a H₂ H₃ → lineLt a H₁ H₃ := by
    intro a H₁ H₂ H₃ h12 h23
    have ⟨hH₁, hH₂, ha₁, ha₂, _⟩ := h12
    have ⟨_, hH₃, _, ha₃, _⟩ := h23
    obtain ⟨b, hb, hba, hab, -⟩ := hex_other_mem hH₁ ha₁
    obtain ⟨c, hc, hca, hac, -⟩ := hex_other_mem hH₂ ha₂
    obtain ⟨d, hd, hda, had, -⟩ := hex_other_mem hH₃ ha₃
    have hp12 : pairOrder a b c = 1 :=
      (hlineLt_iff_witness hH₁ hH₂ ha₁ ha₂ hb hba hc hca).mp h12
    have hp23 : pairOrder a c d = 1 :=
      (hlineLt_iff_witness hH₂ hH₃ ha₂ ha₃ hc hca hd hda).mp h23
    rw [hlineLt_iff_witness hH₁ hH₃ ha₁ ha₃ hb hba hd hda]
    dsimp only [pairOrder] at hp12 hp23 ⊢
    let sb := chi3 χ a.castSucc b.castSucc g
    let sc := chi3 χ a.castSucc c.castSucc g
    let sd := chi3 χ a.castSucc d.castSucc g
    have hsbc : chi3 χ b.castSucc c.castSucc a.castSucc = sb * sc := by
      rw [chi3_rot χ a.castSucc b.castSucc c.castSucc]
      exact sign_eq_mul_of_prod_eq_one hp12
    have hscd : chi3 χ c.castSucc d.castSucc a.castSucc = sc * sd := by
      rw [chi3_rot χ a.castSucc c.castSucc d.castSucc]
      exact sign_eq_mul_of_prod_eq_one hp23
    have hprod_ne : sb * sc * sd ≠ 0 := mul_ne_zero (mul_ne_zero hab hac) had
    rcases SignType.trichotomy (sb * sc * sd) with hneg | hz | hpos
    · have h1 : chi3 χ g d.castSucc a.castSucc * chi3 χ b.castSucc c.castSucc a.castSucc = 1 := by
        rw [chi3_swap02 χ a.castSucc d.castSucc g, hsbc]
        exact sign_neg_case_h1 hneg
      have h2 : 0 ≤ chi3 χ c.castSucc d.castSucc a.castSucc * chi3 χ g b.castSucc a.castSucc := by
        rw [chi3_swap02 χ a.castSucc b.castSucc g, hscd]
        exact sign_neg_case_h2 hneg
      have hgp := chi3_gp_pos_left χ g b.castSucc c.castSucc d.castSucc a.castSucc h1 h2
      rw [chi3_swap02 χ a.castSucc c.castSucc g,
        chi3_rot χ a.castSucc b.castSucc d.castSucc] at hgp
      exact sign_neg_case_end hneg hgp
    · exact absurd hz hprod_ne
    · have h1 : chi3 χ b.castSucc g a.castSucc * chi3 χ c.castSucc d.castSucc a.castSucc = 1 := by
        rw [chi3_rot χ a.castSucc b.castSucc g, hscd]
        exact sign_pos_case_h1 hpos
      have h2 : 0 ≤ chi3 χ d.castSucc g a.castSucc * chi3 χ b.castSucc c.castSucc a.castSucc := by
        rw [chi3_rot χ a.castSucc d.castSucc g, hsbc]
        exact sign_pos_case_h2 hpos
      have hgp := chi3_gp_pos_left χ b.castSucc c.castSucc d.castSucc g a.castSucc h1 h2
      rw [chi3_rot χ a.castSucc b.castSucc d.castSucc,
        chi3_rot χ a.castSucc c.castSucc g] at hgp
      exact sign_pos_case_end hpos hgp
  let SweepInv : Equiv.Perm (Fin n) → Finset (Finset (Fin n)) → Prop := fun perm D ↦
    D ⊆ affLines ∧
      (∀ a : Fin n, ∀ H₁ H₂ : Finset (Fin n), lineLt a H₁ H₂ → H₂ ∈ D → H₁ ∈ D) ∧
      (∀ i j : Fin n, i < j →
        (parG i j → perm i < perm j) ∧
        (¬ parG i j → (perm i < perm j ↔ affLine i j ∉ D)))
  have hSweepInv_init : SweepInv 1 ∅ := by
    refine ⟨Finset.empty_subset _, fun _ _ _ _ h ↦ False.elim (Finset.notMem_empty _ h), ?_⟩
    intro i j hij
    exact ⟨fun _ ↦ hij, fun _ ↦ ⟨fun _ ↦ Finset.notMem_empty _, fun _ ↦ hij⟩⟩
  have hperm_lt_iff : ∀ {perm : Equiv.Perm (Fin n)} {D : Finset (Finset (Fin n))} {u v : Fin n},
      SweepInv perm D → u ≠ v →
      (parG u v → (perm u < perm v ↔
        ∀ d : Fin n, ¬ parG u d →
          chi3 χ u.castSucc v.castSucc d.castSucc * chi3 χ u.castSucc d.castSucc g = 1)) ∧
      (chi3 χ u.castSucc v.castSucc g = -1 → (perm u < perm v ↔ affLine u v ∉ D)) ∧
      (chi3 χ u.castSucc v.castSucc g = 1 → (perm u < perm v ↔ affLine u v ∈ D)) := by
    intro perm D u v hinv huv
    refine ⟨fun hpuv ↦ ?_, fun hneg ↦ ?_, fun hpos ↦ ?_⟩
    · rcases lt_or_gt_of_ne huv with hlt | hgt
      · have hpu : perm u < perm v := (hinv.2.2 u v hlt).1 hpuv
        have hneg_inf := ((hinit u v).mp hlt).resolve_left (by rw [hpar_symm hpuv]; decide) |>.2
        exact ⟨fun _ ↦ hneg_inf, fun _ ↦ hpu⟩
      · have hpv : perm v < perm u := (hinv.2.2 v u hgt).1 (hpar_symm hpuv)
        obtain ⟨d₀, hd₀⟩ : ∃ d₀ : Fin n, ¬ parG u d₀ := by
          by_cases h0 : parG u ⟨0, by omega⟩
          · exact ⟨bRef, fun h ↦ hbRef (hpar_symm (hpar_trans ⟨0, by omega⟩ u bRef
              (hpar_symm h0) h))⟩
          · exact ⟨⟨0, by omega⟩, h0⟩
        have hvu_neg := ((hinit v u).mp hgt).resolve_left (by rw [hpuv]; decide) |>.2
        have hvd₀ : chi3 χ v.castSucc d₀.castSucc g = chi3 χ u.castSucc d₀.castSucc g := by
          rcases SignType.trichotomy (chi3 χ u.castSucc d₀.castSucc g) with hn | hz | hp
          · have hdu : slopeLt d₀ u := by dsimp only [slopeLt]; rw [chi3_swap01, hn]; decide
            have hdv : slopeLt d₀ v := hsl_congr_right hpuv hdu
            dsimp only [slopeLt] at hdv; rw [hn]; rw [chi3_swap01] at hdv
            exact sign_neg_eq_one hdv
          · exact absurd hz hd₀
          · exact (hsl_congr u v d₀ hpuv hp).symm ▸ hp.symm
        have h1 := hvu_neg d₀ (hvd₀ ▸ hd₀)
        rw [hvd₀, chi3_swap01 χ u.castSucc v.castSucc d₀.castSucc, neg_mul] at h1
        exact ⟨fun h ↦ False.elim (lt_asymm h hpv),
          fun hall ↦ False.elim (by have := hall d₀ hd₀; rw [this] at h1; revert h1; decide)⟩
    · have hlt : u < v := (hinit u v).mpr (Or.inl (by rw [chi3_swap01, hneg]; decide))
      exact (hinv.2.2 u v hlt).2 (by dsimp only [parG]; rw [hneg]; decide)
    · have hgt : v < u := (hinit v u).mpr (Or.inl hpos)
      have hvu_iff := (hinv.2.2 v u hgt).2 (by
        dsimp only [parG]; rw [chi3_swap01, hpos]; decide)
      rw [haffLine_comm u v]
      exact ⟨fun hpuv ↦ by_contra fun hnot ↦ lt_asymm hpuv (hvu_iff.mpr hnot),
        fun hmem ↦ by
          rcases lt_or_gt_of_ne (perm.injective.ne huv) with h1 | h2
          · exact h1
          · exact False.elim ((hvu_iff.mp h2) hmem)⟩
  have hmin_sign_above : ∀ {perm : Equiv.Perm (Fin n)} {D : Finset (Finset (Fin n))}
      {p q w : Fin n},
      SweepInv perm D →
      ¬ parG p q →
      affLine p q ∉ D →
      (∀ H ∈ affLines, H ∉ D → p ∈ H → H ≠ affLine p q → lineLt p (affLine p q) H) →
      w ∉ affLine p q →
      ¬ parG p w →
      perm p < perm w →
      chi3 χ p.castSucc q.castSucc w.castSucc = -chi3 χ p.castSucc q.castSucc g := by
    intro perm D p q w hinv hpq hpq_notD hp_min hw_not hp_w hlt_pw
    have hpq_ne : p ≠ q := fun h ↦ hpq (h ▸ hpar_refl p)
    have hpw_ne : p ≠ w := fun h ↦ hp_w (h ▸ hpar_refl p)
    have hHpq_aff : affLine p q ∈ affLines := haffLines_spec.mpr ⟨p, q, hpq, rfl⟩
    have hHpw_aff : affLine p w ∈ affLines := haffLines_spec.mpr ⟨p, w, hp_w, rfl⟩
    have hH_ne : affLine p w ≠ affLine p q := fun hEq ↦
      hw_not (hEq ▸ hmem_affLine_right p w)
    by_cases hpw_D : affLine p w ∈ D
    · have hpw_sign : chi3 χ p.castSucc w.castSucc g = 1 := by
        rcases SignType.trichotomy (chi3 χ p.castSucc w.castSucc g) with hn | hz | hp
        · exact False.elim (((hperm_lt_iff hinv hpw_ne).2.1 hn).mp hlt_pw hpw_D)
        · exact absurd hz hp_w
        · exact hp
      have hlt_line : lineLt p (affLine p w) (affLine p q) := by
        rcases hlineLt_trich hHpw_aff hHpq_aff (hmem_affLine_left p w)
            (hmem_affLine_left p q) hH_ne with h1 | h2
        · exact h1
        · exact False.elim (hpq_notD (hinv.2.1 p _ _ h2 hpw_D))
      have hp_ord := (hlineLt_iff_witness hHpw_aff hHpq_aff (hmem_affLine_left p w)
        (hmem_affLine_left p q) (hmem_affLine_right p w) hpw_ne.symm
        (hmem_affLine_right p q) hpq_ne.symm).mp hlt_line
      dsimp only [pairOrder] at hp_ord
      rw [hpw_sign, one_mul, chi3_swap12 χ p.castSucc q.castSucc w.castSucc] at hp_ord
      exact sign_neg_of_mul_neg_eq_one hp_ord
    · have hpw_sign : chi3 χ p.castSucc w.castSucc g = -1 := by
        rcases SignType.trichotomy (chi3 χ p.castSucc w.castSucc g) with hn | hz | hp
        · exact hn
        · exact absurd hz hp_w
        · exact False.elim (hpw_D (((hperm_lt_iff hinv hpw_ne).2.2 hp).mp hlt_pw))
      have hlt_line : lineLt p (affLine p q) (affLine p w) :=
        hp_min (affLine p w) hHpw_aff hpw_D (hmem_affLine_left p w) hH_ne
      have hp_ord := (hlineLt_iff_witness hHpq_aff hHpw_aff (hmem_affLine_left p q)
        (hmem_affLine_left p w) (hmem_affLine_right p q) hpq_ne.symm
        (hmem_affLine_right p w) hpw_ne.symm).mp hlt_line
      dsimp only [pairOrder] at hp_ord
      rw [hpw_sign] at hp_ord
      exact sign_neg_of_mul_neg1_mul_eq_one hp_ord
  have hmin_sign_below : ∀ {perm : Equiv.Perm (Fin n)} {D : Finset (Finset (Fin n))}
      {p q w : Fin n},
      SweepInv perm D →
      ¬ parG p q →
      affLine p q ∉ D →
      (∀ H ∈ affLines, H ∉ D → p ∈ H → H ≠ affLine p q → lineLt p (affLine p q) H) →
      w ∉ affLine p q →
      ¬ parG p w →
      perm w < perm p →
      chi3 χ p.castSucc q.castSucc w.castSucc = chi3 χ p.castSucc q.castSucc g := by
    intro perm D p q w hinv hpq hpq_notD hp_min hw_not hp_w hlt_wp
    have hpq_ne : p ≠ q := fun h ↦ hpq (h ▸ hpar_refl p)
    have hpw_ne : w ≠ p := fun h ↦ hp_w (h ▸ hpar_refl w)
    have hHpq_aff : affLine p q ∈ affLines := haffLines_spec.mpr ⟨p, q, hpq, rfl⟩
    have hHpw_aff : affLine p w ∈ affLines := haffLines_spec.mpr ⟨p, w, hp_w, rfl⟩
    have hH_ne : affLine p w ≠ affLine p q := fun hEq ↦
      hw_not (hEq ▸ hmem_affLine_right p w)
    by_cases hpw_D : affLine p w ∈ D
    · have hpw_sign : chi3 χ p.castSucc w.castSucc g = -1 := by
        rcases SignType.trichotomy (chi3 χ w.castSucc p.castSucc g) with hn | hz | hp
        · exact False.elim (((hperm_lt_iff hinv hpw_ne).2.1 hn).mp hlt_wp
            (haffLine_comm p w ▸ hpw_D))
        · exact absurd (hpar_symm hz) hp_w
        · rw [chi3_swap01, hp]
      have hlt_line : lineLt p (affLine p w) (affLine p q) := by
        rcases hlineLt_trich hHpw_aff hHpq_aff (hmem_affLine_left p w)
            (hmem_affLine_left p q) hH_ne with h1 | h2
        · exact h1
        · exact False.elim (hpq_notD (hinv.2.1 p _ _ h2 hpw_D))
      have hp_ord := (hlineLt_iff_witness hHpw_aff hHpq_aff (hmem_affLine_left p w)
        (hmem_affLine_left p q) (hmem_affLine_right p w) hpw_ne
        (hmem_affLine_right p q) hpq_ne.symm).mp hlt_line
      dsimp only [pairOrder] at hp_ord
      rw [hpw_sign, chi3_swap12 χ p.castSucc q.castSucc w.castSucc] at hp_ord
      exact sign_eq_of_neg1_mul_neg_eq_one hp_ord
    · have hpw_sign : chi3 χ p.castSucc w.castSucc g = 1 := by
        rcases SignType.trichotomy (chi3 χ w.castSucc p.castSucc g) with hn | hz | hp
        · rw [chi3_swap01, hn]; decide
        · exact absurd (hpar_symm hz) hp_w
        · exact False.elim (hpw_D (haffLine_comm w p ▸
            ((hperm_lt_iff hinv hpw_ne).2.2 hp).mp hlt_wp))
      have hlt_line : lineLt p (affLine p q) (affLine p w) :=
        hp_min (affLine p w) hHpw_aff hpw_D (hmem_affLine_left p w) hH_ne
      have hp_ord := (hlineLt_iff_witness hHpq_aff hHpw_aff (hmem_affLine_left p q)
        (hmem_affLine_left p w) (hmem_affLine_right p q) hpq_ne.symm
        (hmem_affLine_right p w) hpw_ne).mp hlt_line
      dsimp only [pairOrder] at hp_ord
      rw [hpw_sign, mul_one] at hp_ord
      exact sign_eq_of_mul_eq_one hp_ord
  have hSweepStep : ∀ (perm : Equiv.Perm (Fin n)) (D : Finset (Finset (Fin n))),
      SweepInv perm D → D.card < affLines.card →
      ∃ (HStar : Finset (Fin n)) (l r : ℕ) (hr : r < n),
        HStar ∈ affLines ∧ HStar ∉ D ∧ l < r ∧
        (∀ i : Fin n, i ∈ HStar ↔ l ≤ (perm i).val ∧ (perm i).val ≤ r) ∧
        SweepInv (perm.trans (reverseIntervalPerm l r hr)) (insert HStar D) := by
    intro perm D hinv hcard_lt
    let U : Finset (Finset (Fin n)) := affLines \ D
    have hU_nonempty : U.Nonempty := by
      obtain ⟨H, hH_aff, hH_notD⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      exact ⟨H, Finset.mem_sdiff.mpr ⟨hH_aff, hH_notD⟩⟩
    let U_of : Fin n → Finset (Finset (Fin n)) := fun w ↦ U.filter (w ∈ ·)
    have hex_minLine : ∀ w : Fin n, (U_of w).Nonempty →
        ∃ M ∈ U_of w, ∀ H ∈ U_of w, H ≠ M → lineLt w M H := by
      intro w hw
      exact exists_min_of_strictTotalOrderOn (U_of w) hw (lineLt w)
        (fun H _ ↦ hlineLt_irrefl w H)
        (fun _ _ _ h1 h2 ↦ hlineLt_trans h1 h2)
        (fun {H₁ H₂} h1 h2 hne ↦ by
          obtain ⟨h1U, hw1⟩ := Finset.mem_filter.mp h1
          obtain ⟨h2U, hw2⟩ := Finset.mem_filter.mp h2
          exact hlineLt_trich (Finset.mem_sdiff.mp h1U).1 (Finset.mem_sdiff.mp h2U).1 hw1 hw2 hne)
    let Active : Finset (Fin n) := Finset.univ.filter (fun w ↦ (U_of w).Nonempty)
    have hAct_nonempty : Active.Nonempty := by
      obtain ⟨H, hHU⟩ := hU_nonempty
      obtain ⟨i, j, -, hEq⟩ := haffLines_spec.mp (Finset.mem_sdiff.mp hHU).1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        ⟨H, Finset.mem_filter.mpr ⟨hHU, hEq ▸ hmem_affLine_left i j⟩⟩⟩⟩
    let minLine : ∀ w : Fin n, w ∈ Active → Finset (Fin n) := fun w hw ↦
      (hex_minLine w (Finset.mem_filter.mp hw).2).choose
    have hminLine_mem : ∀ (w : Fin n) (hw : w ∈ Active), minLine w hw ∈ U_of w :=
      fun w hw ↦ (hex_minLine w (Finset.mem_filter.mp hw).2).choose_spec.1
    have hminLine_lt : ∀ (w : Fin n) (hw : w ∈ Active) (H : Finset (Fin n)),
        H ∈ U_of w → H ≠ minLine w hw → lineLt w (minLine w hw) H :=
      fun w hw ↦ (hex_minLine w (Finset.mem_filter.mp hw).2).choose_spec.2
    let Cand : Finset (Fin n) := Active.filter (fun u ↦
      ∃ hu : u ∈ Active, ∀ z ∈ minLine u hu, perm u ≤ perm z)
    have hCand_nonempty : Cand.Nonempty := by
      obtain ⟨u₀, hu₀_act, hu₀_min⟩ :=
        Finset.exists_min_image Active (fun u ↦ (perm u).val) hAct_nonempty
      refine ⟨u₀, Finset.mem_filter.mpr ⟨hu₀_act, hu₀_act, fun z hz ↦ ?_⟩⟩
      have hz_act : z ∈ Active := Finset.mem_filter.mpr ⟨Finset.mem_univ z,
        ⟨minLine u₀ hu₀_act, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (hminLine_mem u₀ hu₀_act)).1, hz⟩⟩⟩
      exact Fin.le_def.mpr (hu₀_min z hz_act)
    obtain ⟨aStar, haStar_cand, haStar_max⟩ :=
      Finset.exists_max_image Cand (fun u ↦ (perm u).val) hCand_nonempty
    obtain ⟨haStar_act, _, haStar_low⟩ := Finset.mem_filter.mp haStar_cand
    set HStar : Finset (Fin n) := minLine aStar haStar_act with hHStar_def
    have hHStar_mem : HStar ∈ U_of aStar := hHStar_def ▸ hminLine_mem aStar haStar_act
    obtain ⟨hHStar_U, haStar_in⟩ := Finset.mem_filter.mp hHStar_mem
    obtain ⟨hHStar_aff, hHStar_notD⟩ := Finset.mem_sdiff.mp hHStar_U
    have hno_triangle_ux : ∀ {u x b : Fin n} (hu : u ∈ Active) (hx : x ∈ Active),
        minLine u hu = affLine u b → ¬ parG u b →
        minLine x hx = affLine x u → ¬ parG x u →
        minLine x hx ≠ minLine u hu →
        perm u < perm x → perm x < perm b → False := by
      intro u x b hu hx hMu hub hMx hxu hMne hux hxb
      have hub_notD : affLine u b ∉ D := hMu ▸
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hminLine_mem u hu)).1).2
      have hxu_notD : affLine x u ∉ D := hMx ▸
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hminLine_mem x hx)).1).2
      have hub_sign : chi3 χ u.castSucc b.castSucc g = -1 := by
        have hlt_ub : perm u < perm b := lt_trans hux hxb
        have hub_ne : u ≠ b := fun h ↦ hub (h ▸ hpar_refl u)
        rcases SignType.trichotomy (chi3 χ u.castSucc b.castSucc g) with hn | hz | hp
        · exact hn
        · exact absurd hz hub
        · exact False.elim (hub_notD (((hperm_lt_iff hinv hub_ne).2.2 hp).mp hlt_ub))
      have hux_sign : chi3 χ u.castSucc x.castSucc g = -1 := by
        have hux_ne : u ≠ x := fun h ↦ hxu (h ▸ hpar_refl x)
        rcases SignType.trichotomy (chi3 χ u.castSucc x.castSucc g) with hn | hz | hp
        · exact hn
        · exact absurd (hpar_symm hz) hxu
        · exact False.elim (hxu_notD (haffLine_comm u x ▸
            ((hperm_lt_iff hinv hux_ne).2.2 hp).mp hux))
      have hx_not_Mu : x ∉ affLine u b := fun hxin ↦ by
        obtain ⟨-, heq⟩ := haffLine_eq_of_mem hub
          (fun h : x = u ↦ lt_irrefl _ (h ▸ hux)) hxin (hmem_affLine_left u b)
        exact hMne (hMx.trans (heq.trans hMu.symm))
      have hb_not_Mx : b ∉ affLine x u := fun hbin ↦ by
        obtain ⟨-, heq⟩ := haffLine_eq_of_mem hxu
          (fun h : u = b ↦ hub (h ▸ hpar_refl u)) (hmem_affLine_right x u) hbin
        exact hMne (hMx.trans (heq.symm.trans hMu.symm))
      have h1 : chi3 χ u.castSucc b.castSucc x.castSucc = 1 := by
        have h := hmin_sign_above hinv hub hub_notD
          (fun H hHa hHd huH hne ↦ hMu ▸ hminLine_lt u hu H
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hHa, hHd⟩, huH⟩) (hMu.symm ▸ hne))
          hx_not_Mu (fun hp ↦ hxu (hpar_symm hp)) hux
        rw [hub_sign] at h; exact h
      have hxu_pos : chi3 χ x.castSucc u.castSucc g = 1 := by rw [chi3_swap01, hux_sign]; decide
      have h2 : chi3 χ x.castSucc u.castSucc b.castSucc = -1 := by
        by_cases hpar_xb : parG x b
        · have hxb_ne : x ≠ b := fun h ↦ lt_irrefl _ (h ▸ hxb)
          have hall := ((hperm_lt_iff hinv hxb_ne).1 hpar_xb).mp hxb u hxu
          rw [hxu_pos, mul_one, chi3_swap12 χ x.castSucc u.castSucc b.castSucc] at hall
          exact sign_neg_eq_one hall
        · have h := hmin_sign_above hinv hxu hxu_notD
            (fun H hHa hHd hxH hne ↦ hMx ▸ hminLine_lt x hx H
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hHa, hHd⟩, hxH⟩) (hMx.symm ▸ hne))
            hb_not_Mx hpar_xb hxb
          rw [hxu_pos] at h; exact h
      rw [chi3_swap01 χ u.castSucc x.castSucc b.castSucc,
        chi3_swap12 χ u.castSucc b.castSucc x.castSucc, neg_neg, h1] at h2
      exact absurd h2 (by decide)
    have hReady : ∀ c ∈ HStar, ∃ hc : c ∈ Active, minLine c hc = HStar := by
      intro c₀ hc₀
      have hc₀_act : c₀ ∈ Active := Finset.mem_filter.mpr ⟨Finset.mem_univ c₀,
        ⟨HStar, Finset.mem_filter.mpr ⟨hHStar_U, hc₀⟩⟩⟩
      refine ⟨hc₀_act, ?_⟩
      by_contra hMc₀_ne
      have haStar_lt_c₀ : perm aStar < perm c₀ :=
        lt_of_le_of_ne (haStar_low c₀ hc₀) fun hEq ↦
          hMc₀_ne (by cases perm.injective hEq; rfl)
      have hac₀_ne : aStar ≠ c₀ := fun h ↦ haStar_lt_c₀.ne (congrArg perm h)
      obtain ⟨i₀, j₀, hij₀, hHStar_ij⟩ := haffLines_spec.mp hHStar_aff
      obtain ⟨hnot_par_ac₀, hHStar_eq⟩ := haffLine_eq_of_mem hij₀ hac₀_ne
        (hHStar_ij ▸ haStar_in) (hHStar_ij ▸ hc₀)
      have hHStar_eq' : HStar = affLine aStar c₀ := hHStar_ij.trans hHStar_eq.symm
      have hM_ac₀ : minLine aStar haStar_act = affLine aStar c₀ := hHStar_def.symm.trans hHStar_eq'
      have hac₀_sign : chi3 χ aStar.castSucc c₀.castSucc g = -1 := by
        rcases SignType.trichotomy (chi3 χ aStar.castSucc c₀.castSucc g) with hn | hz | hp
        · exact hn
        · exact absurd hz hnot_par_ac₀
        · exact False.elim (hHStar_notD (hHStar_eq'.symm ▸
            ((hperm_lt_iff hinv hac₀_ne).2.2 hp).mp haStar_lt_c₀))
      let B : Finset (Fin n) := Active.filter (fun x ↦
        ∃ hx : x ∈ Active,
          perm aStar < perm x ∧ perm x ≤ perm c₀ ∧ minLine x hx ≠ HStar)
      have hc₀_B : c₀ ∈ B := Finset.mem_filter.mpr
        ⟨hc₀_act, hc₀_act, haStar_lt_c₀, le_rfl, hMc₀_ne⟩
      obtain ⟨x, hx_B, hx_min⟩ :=
        Finset.exists_min_image B (fun x ↦ (perm x).val) ⟨c₀, hc₀_B⟩
      obtain ⟨hx_act, _, hax_lt, hxc₀_le, hMx_ne⟩ := Finset.mem_filter.mp hx_B
      have hx_not_cand : x ∉ Cand := fun hxc ↦
        not_le_of_gt (Fin.lt_def.mp hax_lt) (haStar_max x hxc)
      have hex_d : ∃ d ∈ minLine x hx_act, perm d < perm x := by
        by_contra hnot
        push Not at hnot
        exact hx_not_cand (Finset.mem_filter.mpr ⟨hx_act, hx_act, hnot⟩)
      obtain ⟨d, hd_Mx, hdx_lt⟩ := hex_d
      have hdx_ne : x ≠ d := fun h ↦ hdx_lt.ne (congrArg perm h.symm)
      obtain ⟨hMx_U, hx_in_Mx⟩ := Finset.mem_filter.mp (hminLine_mem x hx_act)
      obtain ⟨hMx_aff, hMx_notD⟩ := Finset.mem_sdiff.mp hMx_U
      obtain ⟨ix, jx, hijx, hMx_ij⟩ := haffLines_spec.mp hMx_aff
      obtain ⟨hnot_par_xd, hMx_eq⟩ := haffLine_eq_of_mem hijx hdx_ne
        (hMx_ij ▸ hx_in_Mx) (hMx_ij ▸ hd_Mx)
      have hMx_eq' : minLine x hx_act = affLine x d := hMx_ij.trans hMx_eq.symm
      have had_lt : perm aStar < perm d := by
        by_contra hd_le_a
        push Not at hd_le_a
        rcases eq_or_lt_of_le hd_le_a with hda_eq | hda_lt
        · have hd_eq : d = aStar := perm.injective hda_eq
          subst hd_eq
          have hxc₀_lt : perm x < perm c₀ := lt_of_le_of_ne hxc₀_le fun hEq ↦ by
            have hxeq : x = c₀ := perm.injective hEq
            exact hMx_ne (by rw [hMx_eq', hxeq, haffLine_comm, hHStar_eq'])
          exact hno_triangle_ux haStar_act hx_act hM_ac₀ hnot_par_ac₀
            hMx_eq' hnot_par_xd (hHStar_def ▸ hMx_ne) hax_lt hxc₀_lt
        · have hd_not_HStar : d ∉ HStar := fun hdin ↦
            not_le_of_gt hda_lt (haStar_low d hdin)
          have hac₀d_sign : chi3 χ aStar.castSucc c₀.castSucc d.castSucc = -1 := by
            by_cases hpar_ad : parG aStar d
            · have had_ne : d ≠ aStar := fun h ↦ hda_lt.ne (congrArg perm h)
              have hall := ((hperm_lt_iff hinv had_ne).1 (hpar_symm hpar_ad)).mp hda_lt
                c₀ (fun hp ↦ hnot_par_ac₀ (hpar_trans aStar d c₀ hpar_ad hp))
              have hdc₀ : chi3 χ d.castSucc c₀.castSucc g = -1 := by
                rcases SignType.trichotomy (chi3 χ d.castSucc c₀.castSucc g) with hn | hz | hp
                · exact hn
                · exact absurd (hpar_trans aStar d c₀ hpar_ad hz) hnot_par_ac₀
                · have hc₀a : slopeLt c₀ aStar := by
                    dsimp only [slopeLt]; rw [chi3_swap01, hac₀_sign]; decide
                  have hc₀d : slopeLt c₀ d := hsl_congr_right hpar_ad hc₀a
                  dsimp only [slopeLt] at hc₀d
                  rw [chi3_swap01, hp] at hc₀d; exact absurd hc₀d (by decide)
              rw [hdc₀, chi3_rot2 χ aStar.castSucc c₀.castSucc d.castSucc] at hall
              exact sign_mul_neg1_eq_one hall
            · have h := hmin_sign_below hinv hnot_par_ac₀ (hHStar_eq' ▸ hHStar_notD)
                (fun H hHa hHd haH hne ↦ hM_ac₀ ▸ hminLine_lt aStar haStar_act H
                  (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hHa, hHd⟩, haH⟩)
                  (hM_ac₀.symm ▸ hne))
                (hHStar_eq' ▸ hd_not_HStar) hpar_ad hda_lt
              rw [hac₀_sign] at h; exact h
          have hdx_sign : chi3 χ d.castSucc x.castSucc g = -1 := by
            rcases SignType.trichotomy (chi3 χ d.castSucc x.castSucc g) with hn | hz | hp
            · exact hn
            · exact absurd (hpar_symm hz) hnot_par_xd
            · exact False.elim (hMx_notD (hMx_eq' ▸ haffLine_comm d x ▸
                ((hperm_lt_iff hinv hdx_ne.symm).2.2 hp).mp hdx_lt))
          have hxd_pos : chi3 χ x.castSucc d.castSucc g = 1 := by
            rw [chi3_swap01, hdx_sign]; decide
          rcases eq_or_lt_of_le hxc₀_le with hxc₀_eq | hxc₀_lt
          · have hxeq : x = c₀ := perm.injective hxc₀_eq
            subst hxeq
            have hc₀a_pos : chi3 χ x.castSucc aStar.castSucc g = 1 := by
              rw [chi3_swap01, hac₀_sign]; decide
            have ha_not_Mx : aStar ∉ affLine x d := fun hain ↦ by
              obtain ⟨-, heq⟩ := haffLine_eq_of_mem hnot_par_xd hac₀_ne.symm
                (hmem_affLine_left x d) hain
              exact hMx_ne (hMx_eq'.trans (heq.symm.trans
                (haffLine_comm x aStar |>.trans hHStar_eq'.symm)))
            have hlt_line : lineLt x (affLine x d) HStar :=
              hMx_eq' ▸ hminLine_lt x hx_act HStar
                (Finset.mem_filter.mpr ⟨hHStar_U, hc₀⟩) hMx_ne.symm
            have hp_ord := (hlineLt_iff_witness (hMx_eq' ▸ hMx_aff) hHStar_aff
              (hmem_affLine_left x d) hc₀ (hmem_affLine_right x d) hdx_ne.symm
              haStar_in hac₀_ne).mp hlt_line
            dsimp only [pairOrder] at hp_ord
            rw [hxd_pos, hc₀a_pos, one_mul, one_mul,
              chi3_rot χ aStar.castSucc x.castSucc d.castSucc, hac₀d_sign] at hp_ord
            exact absurd hp_ord (by decide)
          · have ha_not_Mx : aStar ∉ affLine x d := fun hain ↦ by
              obtain ⟨hnot_xa, heq⟩ := haffLine_eq_of_mem hnot_par_xd
                (fun h : x = aStar ↦ hax_lt.ne (congrArg perm h.symm))
                (hmem_affLine_left x d) hain
              exact hno_triangle_ux haStar_act hx_act hHStar_eq' hnot_par_ac₀
                (hMx_eq'.trans heq.symm) hnot_xa hMx_ne hax_lt hxc₀_lt
            have hx_not_HStar : x ∉ affLine aStar c₀ := fun hxin ↦ by
              have hax_ne' : aStar ≠ x := fun h ↦ hax_lt.ne (congrArg perm h)
              have hxc₀_ne' : x ≠ c₀ := fun h ↦ hxc₀_lt.ne (congrArg perm h)
              obtain ⟨hnot_ax, heq_ax⟩ := haffLine_eq_of_mem hnot_par_ac₀ hax_ne'
                (hmem_affLine_left aStar c₀) hxin
              obtain ⟨hnot_xc₀, heq_xc₀⟩ := haffLine_eq_of_mem hnot_par_ac₀ hxc₀_ne'
                hxin (hmem_affLine_right aStar c₀)
              have hxc₀_s : chi3 χ x.castSucc c₀.castSucc g = -1 := by
                rcases SignType.trichotomy (chi3 χ x.castSucc c₀.castSucc g) with hn | hz | hp
                · exact hn
                · exact absurd hz hnot_xc₀
                · exact False.elim (hHStar_notD (hHStar_eq'.symm ▸ heq_xc₀ ▸
                    ((hperm_lt_iff hinv hxc₀_ne').2.2 hp).mp hxc₀_lt))
              have hlt_line : lineLt x (affLine x d) HStar :=
                hMx_eq' ▸ hminLine_lt x hx_act HStar
                  (Finset.mem_filter.mpr ⟨hHStar_U, hHStar_eq'.symm ▸ hxin⟩) hMx_ne.symm
              have hp_ord := (hlineLt_iff_witness (hMx_eq' ▸ hMx_aff) hHStar_aff
                (hmem_affLine_left x d) (hHStar_eq'.symm ▸ hxin)
                (hmem_affLine_right x d) hdx_ne.symm hc₀ hxc₀_ne'.symm).mp hlt_line
              dsimp only [pairOrder] at hp_ord
              rw [hxd_pos, hxc₀_s, one_mul] at hp_ord
              have hxdc₀ : chi3 χ x.castSucc d.castSucc c₀.castSucc = -1 := by
                rw [neg_one_mul] at hp_ord
                exact sign_neg_eq_one hp_ord
              have huxb0 : chi3 χ aStar.castSucc x.castSucc c₀.castSucc = 0 := by
                rw [chi3_swap12 χ aStar.castSucc c₀.castSucc x.castSucc]
                have hz : chi3 χ aStar.castSucc c₀.castSucc x.castSucc = 0 := by
                  simpa [affLine] using hxin
                rw [hz, neg_zero]
              have hgp := chi3_gp_zero χ aStar.castSucc x.castSucc d.castSucc g c₀.castSucc huxb0
              have h1 : chi3 χ aStar.castSucc g c₀.castSucc = 1 := by
                rw [chi3_swap12, hac₀_sign]; decide
              have h2 : chi3 χ x.castSucc g c₀.castSucc = 1 := by
                rw [chi3_swap12, hxc₀_s]; decide
              have h3 : chi3 χ aStar.castSucc d.castSucc c₀.castSucc = 1 := by
                rw [chi3_swap12, hac₀d_sign]; decide
              rw [h1, h2, h3, hxdc₀] at hgp
              exact absurd hgp (by decide)
            have hc₀_not_Mx : c₀ ∉ affLine x d := fun hc₀in ↦ by
              have hdc₀_ne : d ≠ c₀ :=
                fun h ↦ (lt_trans hda_lt haStar_lt_c₀).ne (congrArg perm h)
              obtain ⟨hnot_dc₀, heq_dc₀⟩ := haffLine_eq_of_mem hnot_par_xd hdc₀_ne
                (hMx_eq' ▸ hd_Mx) hc₀in
              have hdc₀_s : chi3 χ d.castSucc c₀.castSucc g = -1 := by
                rcases SignType.trichotomy (chi3 χ d.castSucc c₀.castSucc g) with hn | hz | hp
                · exact hn
                · exact absurd hz hnot_dc₀
                · exact False.elim (hMx_notD (hMx_eq' ▸ heq_dc₀ ▸
                    ((hperm_lt_iff hinv hdc₀_ne).2.2 hp).mp (lt_trans hda_lt haStar_lt_c₀)))
              have haxd : chi3 χ aStar.castSucc x.castSucc d.castSucc = 1 := by
                by_cases hpar_ax : parG aStar x
                · have hax_ne' : aStar ≠ x := fun h ↦ hax_lt.ne (congrArg perm h)
                  have had_s : chi3 χ aStar.castSucc d.castSucc g = 1 :=
                    hsl_congr x aStar d (hpar_symm hpar_ax) hxd_pos
                  have hall := ((hperm_lt_iff hinv hax_ne').1 hpar_ax).mp hax_lt d
                    (by dsimp only [parG]; rw [had_s]; decide)
                  rwa [had_s, mul_one] at hall
                · have h := hmin_sign_below hinv hnot_par_xd (hMx_eq' ▸ hMx_notD)
                    (fun H hHa hHd hxH hne ↦ hMx_eq' ▸ hminLine_lt x hx_act H
                      (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hHa, hHd⟩, hxH⟩)
                      (hMx_eq'.symm ▸ hne))
                    ha_not_Mx (fun hp ↦ hpar_ax (hpar_symm hp)) hax_lt
                  rwa [hxd_pos, chi3_rot χ aStar.castSucc x.castSucc d.castSucc] at h
              have hxbd0 : chi3 χ x.castSucc c₀.castSucc d.castSucc = 0 := by
                rw [chi3_swap12 χ x.castSucc d.castSucc c₀.castSucc]
                have hz : chi3 χ x.castSucc d.castSucc c₀.castSucc = 0 := by
                  simpa [affLine] using hc₀in
                rw [hz, neg_zero]
              have hgp := chi3_gp_zero χ x.castSucc c₀.castSucc aStar.castSucc g d.castSucc hxbd0
              have h1 : chi3 χ x.castSucc g d.castSucc = -1 := by
                rw [chi3_rot χ d.castSucc x.castSucc g, hdx_sign]
              have h2 : chi3 χ c₀.castSucc aStar.castSucc d.castSucc = 1 := by
                rw [chi3_swap01, hac₀d_sign]; decide
              have h3 : chi3 χ x.castSucc aStar.castSucc d.castSucc = -1 := by
                rw [chi3_swap01, haxd]
              have h4 : chi3 χ c₀.castSucc g d.castSucc = -1 := by
                rw [chi3_rot χ d.castSucc c₀.castSucc g, hdc₀_s]
              rw [h1, h2, h3, h4] at hgp
              exact absurd hgp (by decide)
            have huxd : chi3 χ aStar.castSucc x.castSucc d.castSucc = 1 := by
              by_cases hpar_ax : parG aStar x
              · have hax_ne' : aStar ≠ x := fun h ↦ hax_lt.ne (congrArg perm h)
                have had_s : chi3 χ aStar.castSucc d.castSucc g = 1 :=
                  hsl_congr x aStar d (hpar_symm hpar_ax) hxd_pos
                have hall := ((hperm_lt_iff hinv hax_ne').1 hpar_ax).mp hax_lt d
                  (by dsimp only [parG]; rw [had_s]; decide)
                rwa [had_s, mul_one] at hall
              · have h := hmin_sign_below hinv hnot_par_xd (hMx_eq' ▸ hMx_notD)
                  (fun H hHa hHd hxH hne ↦ hMx_eq' ▸ hminLine_lt x hx_act H
                    (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hHa, hHd⟩, hxH⟩)
                    (hMx_eq'.symm ▸ hne))
                  ha_not_Mx (fun hp ↦ hpar_ax (hpar_symm hp)) hax_lt
                rwa [hxd_pos, chi3_rot χ aStar.castSucc x.castSucc d.castSucc] at h
            have hxbd : chi3 χ x.castSucc c₀.castSucc d.castSucc = 1 := by
              by_cases hpar_xc₀ : parG x c₀
              · have hxc₀_ne' : x ≠ c₀ := fun h ↦ hxc₀_lt.ne (congrArg perm h)
                have hall := ((hperm_lt_iff hinv hxc₀_ne').1 hpar_xc₀).mp hxc₀_lt d hnot_par_xd
                rwa [hxd_pos, mul_one] at hall
              · have h := hmin_sign_above hinv hnot_par_xd (hMx_eq' ▸ hMx_notD)
                  (fun H hHa hHd hxH hne ↦ hMx_eq' ▸ hminLine_lt x hx_act H
                    (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hHa, hHd⟩, hxH⟩)
                    (hMx_eq'.symm ▸ hne))
                  hc₀_not_Mx hpar_xc₀ hxc₀_lt
                rw [hxd_pos, chi3_swap12 χ x.castSucc c₀.castSucc d.castSucc] at h
                exact sign_neg_eq_neg1 h
            have hda_nonpos : chi3 χ d.castSucc aStar.castSucc g ≤ 0 := by
              rcases SignType.trichotomy (chi3 χ d.castSucc aStar.castSucc g) with hn | hz | hp
              · rw [hn]; decide
              · rw [hz]
              · exfalso
                have hda_ne : d ≠ aStar := fun h ↦ hda_lt.ne (congrArg perm h)
                have hda_inD : affLine d aStar ∈ D :=
                  ((hperm_lt_iff hinv hda_ne).2.2 hp).mp hda_lt
                have hnot_da : ¬ parG d aStar := by dsimp only [parG]; rw [hp]; decide
                have hnot_dx : ¬ parG d x := fun hp' ↦ hnot_par_xd (hpar_symm hp')
                have hHda_aff : affLine d aStar ∈ affLines :=
                  haffLines_spec.mpr ⟨d, aStar, hnot_da, rfl⟩
                have hHdx_aff : affLine d x ∈ affLines :=
                  haffLines_spec.mpr ⟨d, x, hnot_dx, rfl⟩
                have hHdx_notD : affLine d x ∉ D := haffLine_comm x d ▸ hMx_eq' ▸ hMx_notD
                have hH_ne_da : affLine d aStar ≠ affLine d x := fun hEq ↦
                  ha_not_Mx (haffLine_comm d x ▸ hEq ▸ hmem_affLine_right d aStar)
                have hlt_line : lineLt d (affLine d aStar) (affLine d x) := by
                  rcases hlineLt_trich hHda_aff hHdx_aff (hmem_affLine_left d aStar)
                      (hmem_affLine_left d x) hH_ne_da with h1 | h2
                  · exact h1
                  · exact False.elim (hHdx_notD (hinv.2.1 d _ _ h2 hda_inD))
                have hp_ord := (hlineLt_iff_witness hHda_aff hHdx_aff
                  (hmem_affLine_left d aStar) (hmem_affLine_left d x)
                  (hmem_affLine_right d aStar) hda_ne.symm
                  (hmem_affLine_right d x) hdx_ne).mp hlt_line
                dsimp only [pairOrder] at hp_ord
                rw [hp, hdx_sign, one_mul,
                  chi3_swap01 χ aStar.castSucc d.castSucc x.castSucc,
                  chi3_swap12 χ aStar.castSucc x.castSucc d.castSucc, neg_neg, huxd] at hp_ord
                exact absurd hp_ord (by decide)
            have hdc₀_nonpos : chi3 χ d.castSucc c₀.castSucc g ≤ 0 := by
              have hc₀a_sl : slopeLt c₀ aStar := by
                dsimp only [slopeLt]; rw [chi3_swap01, hac₀_sign]; decide
              rcases SignType.trichotomy (chi3 χ d.castSucc aStar.castSucc g) with hn | hz | hp
              · have had_sl : slopeLt aStar d := by
                  dsimp only [slopeLt]; rw [chi3_swap01, hn]; decide
                have hc₀d_sl : slopeLt c₀ d := hsl_trans c₀ aStar d hc₀a_sl had_sl
                dsimp only [slopeLt] at hc₀d_sl
                rw [chi3_swap01, hc₀d_sl]; decide
              · have hc₀d_sl : slopeLt c₀ d := hsl_congr_right (hpar_symm hz) hc₀a_sl
                dsimp only [slopeLt] at hc₀d_sl
                rw [chi3_swap01, hc₀d_sl]; decide
              · rw [hp] at hda_nonpos; exact absurd hda_nonpos (by decide)
            have hgp := chi3_gp χ g aStar.castSucc x.castSucc c₀.castSucc d.castSucc
              (by
                rw [chi3_swap01 χ c₀.castSucc g d.castSucc, chi3_rot χ d.castSucc c₀.castSucc g,
                  huxd, mul_one]
                exact sign_neg_nonneg_of_nonpos hdc₀_nonpos)
              (by
                rw [hxbd, one_mul, chi3_swap01 χ aStar.castSucc g d.castSucc,
                  chi3_rot χ d.castSucc aStar.castSucc g]
                exact sign_neg_nonneg_of_nonpos hda_nonpos)
            rw [chi3_swap01 χ x.castSucc g d.castSucc, chi3_rot χ d.castSucc x.castSucc g,
              hdx_sign, hac₀d_sign] at hgp
            exact absurd hgp (by decide)
      have hd_act : d ∈ Active := Finset.mem_filter.mpr ⟨Finset.mem_univ d,
        ⟨minLine x hx_act, Finset.mem_filter.mpr ⟨hMx_U, hd_Mx⟩⟩⟩
      have hMd_ne : minLine d hd_act ≠ HStar := fun hMd_eq ↦ by
        have hd_in_HStar : d ∈ HStar := hMd_eq ▸
          (Finset.mem_filter.mp (hminLine_mem d hd_act)).2
        have hdc₀_lt : perm d < perm c₀ := lt_of_lt_of_le hdx_lt hxc₀_le
        have hdc₀_ne : d ≠ c₀ := fun h ↦ hdc₀_lt.ne (congrArg perm h)
        obtain ⟨hnot_dc₀, hHStar_dc₀⟩ := haffLine_eq_of_mem hnot_par_ac₀ hdc₀_ne
          (hHStar_eq' ▸ hd_in_HStar) (hHStar_eq' ▸ hc₀)
        have hxc₀_lt : perm x < perm c₀ := lt_of_le_of_ne hxc₀_le fun hEq ↦ by
          have hxeq : x = c₀ := perm.injective hEq
          exact hMx_ne (by rw [hMx_eq', hxeq, haffLine_comm, hHStar_dc₀, ← hHStar_eq'])
        exact hno_triangle_ux hd_act hx_act (hMd_eq.trans (hHStar_eq'.trans hHStar_dc₀.symm))
          hnot_dc₀ hMx_eq' hnot_par_xd (hMd_eq.symm ▸ hMx_ne) hdx_lt hxc₀_lt
      have hd_B : d ∈ B := Finset.mem_filter.mpr
        ⟨hd_act, hd_act, had_lt, le_trans hdx_lt.le hxc₀_le, hMd_ne⟩
      exact not_le_of_gt (Fin.lt_def.mp hdx_lt) (hx_min d hd_B)
    obtain ⟨bMax, hbMax_in, hbMax_max⟩ :=
      Finset.exists_max_image HStar (fun c ↦ (perm c).val) ⟨aStar, haStar_in⟩
    let l : ℕ := (perm aStar).val
    let r : ℕ := (perm bMax).val
    have hr_lt : r < n := (perm bMax).isLt
    have hl_lt_r : l < r := by
      obtain ⟨c, hc, hca, -, -⟩ := hex_other_mem hHStar_aff haStar_in
      have hlt_ac : perm aStar < perm c :=
        lt_of_le_of_ne (haStar_low c hc) fun hEq ↦ hca (perm.injective hEq).symm
      exact lt_of_lt_of_le (Fin.lt_def.mp hlt_ac) (hbMax_max c hc)
    have habMax_ne : aStar ≠ bMax := fun h ↦ hl_lt_r.ne (congrArg (fun z ↦ (perm z).val) h)
    obtain ⟨i₀, j₀, hij₀, hHStar_ij⟩ := haffLines_spec.mp hHStar_aff
    obtain ⟨hnot_par_ab, hHStar_ab⟩ := haffLine_eq_of_mem hij₀ habMax_ne
      (hHStar_ij ▸ haStar_in) (hHStar_ij ▸ hbMax_in)
    have hHStar_ab' : HStar = affLine aStar bMax := hHStar_ij.trans hHStar_ab.symm
    have hM_ab : minLine aStar haStar_act = affLine aStar bMax := hHStar_def.symm.trans hHStar_ab'
    have hab_sign : chi3 χ aStar.castSucc bMax.castSucc g = -1 := by
      rcases SignType.trichotomy (chi3 χ aStar.castSucc bMax.castSucc g) with hn | hz | hp
      · exact hn
      · exact absurd hz hnot_par_ab
      · exact False.elim (hHStar_notD (hHStar_ab'.symm ▸
          ((hperm_lt_iff hinv habMax_ne).2.2 hp).mp (Fin.lt_def.mpr hl_lt_r)))
    have hba_sign : chi3 χ bMax.castSucc aStar.castSucc g = 1 := by
      rw [chi3_swap01, hab_sign]; decide
    obtain ⟨hbMax_act, hMbMax⟩ := hReady bMax hbMax_in
    have hContig : ∀ w : Fin n, w ∈ HStar ↔ l ≤ (perm w).val ∧ (perm w).val ≤ r := by
      intro w
      refine ⟨fun hw ↦ ⟨Fin.le_def.mp (haStar_low w hw), hbMax_max w hw⟩, fun ⟨hlw, hwr⟩ ↦ ?_⟩
      by_contra hw_not
      have hlt_aw : perm aStar < perm w := lt_of_le_of_ne (Fin.le_def.mpr hlw) fun hEq ↦
        hw_not (perm.injective hEq ▸ haStar_in)
      have hlt_wb : perm w < perm bMax := lt_of_le_of_ne (Fin.le_def.mpr hwr) fun hEq ↦
        hw_not (perm.injective hEq.symm ▸ hbMax_in)
      by_cases hpar_aw : parG aStar w
      · have haw_ne : aStar ≠ w := fun h ↦ hlt_aw.ne (congrArg perm h)
        have hall := ((hperm_lt_iff hinv haw_ne).1 hpar_aw).mp hlt_aw bMax hnot_par_ab
        rw [hab_sign] at hall
        have hawb : chi3 χ aStar.castSucc w.castSucc bMax.castSucc = -1 :=
          sign_mul_neg1_eq_one hall
        have hpar_bw : ¬ parG bMax w := fun hp ↦
          hnot_par_ab (hpar_trans aStar w bMax hpar_aw (hpar_symm hp))
        have hbaw : chi3 χ bMax.castSucc aStar.castSucc w.castSucc = 1 := by
          have h := hmin_sign_below hinv (fun hp ↦ hnot_par_ab (hpar_symm hp))
            (haffLine_comm aStar bMax ▸ hHStar_ab' ▸ hHStar_notD)
            (fun H hHa hHd hbH hne ↦ by
              have hEq : minLine bMax hbMax_act = affLine bMax aStar :=
                hMbMax.trans (hHStar_ab'.trans (haffLine_comm aStar bMax))
              exact hEq ▸ hminLine_lt bMax hbMax_act H
                (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hHa, hHd⟩, hbH⟩) (hEq.symm ▸ hne))
            (haffLine_comm aStar bMax ▸ hHStar_ab' ▸ hw_not) hpar_bw hlt_wb
          rwa [hba_sign] at h
        rw [chi3_swap01 χ aStar.castSucc bMax.castSucc w.castSucc,
          chi3_swap12 χ aStar.castSucc w.castSucc bMax.castSucc, neg_neg, hawb] at hbaw
        exact absurd hbaw (by decide)
      · have habw : chi3 χ aStar.castSucc bMax.castSucc w.castSucc = 1 := by
          have h := hmin_sign_above hinv hnot_par_ab (hHStar_ab' ▸ hHStar_notD)
            (fun H hHa hHd haH hne ↦ hM_ab ▸ hminLine_lt aStar haStar_act H
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hHa, hHd⟩, haH⟩)
              (hM_ab.symm ▸ hne))
            (hHStar_ab' ▸ hw_not) hpar_aw hlt_aw
          rw [hab_sign] at h; exact h
        by_cases hpar_bw : parG bMax w
        · have hwb_ne : w ≠ bMax := fun h ↦ hlt_wb.ne (congrArg perm h)
          have hwa_pos : chi3 χ w.castSucc aStar.castSucc g = 1 :=
            hsl_congr bMax w aStar hpar_bw hba_sign
          have hall := ((hperm_lt_iff hinv hwb_ne).1 (hpar_symm hpar_bw)).mp hlt_wb aStar
            (by dsimp only [parG]; rw [hwa_pos]; decide)
          rw [hwa_pos, mul_one, chi3_swap02 χ aStar.castSucc bMax.castSucc w.castSucc,
            habw] at hall
          exact absurd hall (by decide)
        · have hbaw : chi3 χ bMax.castSucc aStar.castSucc w.castSucc = 1 := by
            have h := hmin_sign_below hinv (fun hp ↦ hnot_par_ab (hpar_symm hp))
              (haffLine_comm aStar bMax ▸ hHStar_ab' ▸ hHStar_notD)
              (fun H hHa hHd hbH hne ↦ by
                have hEq : minLine bMax hbMax_act = affLine bMax aStar :=
                  hMbMax.trans (hHStar_ab'.trans (haffLine_comm aStar bMax))
                exact hEq ▸ hminLine_lt bMax hbMax_act H
                  (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hHa, hHd⟩, hbH⟩)
                  (hEq.symm ▸ hne))
              (haffLine_comm aStar bMax ▸ hHStar_ab' ▸ hw_not) hpar_bw hlt_wb
            rwa [hba_sign] at h
          rw [chi3_swap01 χ aStar.castSucc bMax.castSucc w.castSucc, habw] at hbaw
          exact absurd hbaw (by decide)
    refine ⟨HStar, l, r, hr_lt, hHStar_aff, hHStar_notD, hl_lt_r, hContig, ?_⟩
    refine ⟨Finset.insert_subset_iff.mpr ⟨hHStar_aff, hinv.1⟩, ?_, ?_⟩
    · intro a H₁ H₂ hlt12 hH₂_mem
      rcases Finset.mem_insert.mp hH₂_mem with rfl | hH₂_D
      · obtain ⟨hc_act, hMc⟩ := hReady a hlt12.2.2.2.1
        by_contra hnot_mem
        have hH₁_notD : H₁ ∉ D := fun h ↦ hnot_mem (Finset.mem_insert_of_mem h)
        have hH₁_ne : H₁ ≠ HStar := fun h ↦ hnot_mem (h ▸ Finset.mem_insert_self _ _)
        have hH₁_U : H₁ ∈ U_of a := Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hlt12.1, hH₁_notD⟩, hlt12.2.2.1⟩
        exact hlineLt_irrefl a H₁
          (hlineLt_trans hlt12 (hMc ▸ hminLine_lt a hc_act H₁ hH₁_U (hMc.symm ▸ hH₁_ne)))
      · exact Finset.mem_insert_of_mem (hinv.2.1 a H₁ H₂ hlt12 hH₂_D)
    · intro i j hij
      obtain ⟨hp_par, hp_npar⟩ := hinv.2.2 i j hij
      refine ⟨fun hpij ↦ ?_, fun hnpij ↦ ?_⟩
      · have hnot_both : ¬ ((l ≤ (perm i).val ∧ (perm i).val ≤ r) ∧
            (l ≤ (perm j).val ∧ (perm j).val ≤ r)) := fun ⟨hi, hj⟩ ↦ by
          obtain ⟨hnp, -⟩ := haffLine_eq_of_mem hij₀ hij.ne
            (hHStar_ij ▸ (hContig i).mpr hi) (hHStar_ij ▸ (hContig j).mpr hj)
          exact hnp hpij
        simp only [Equiv.trans_apply]
        exact (reverseIntervalPerm_lt_iff_of_not_both hr_lt hnot_both).mpr (hp_par hpij)
      · simp only [Equiv.trans_apply, Finset.mem_insert, not_or]
        by_cases hEq : affLine i j = HStar
        · have hi_in : l ≤ (perm i).val ∧ (perm i).val ≤ r :=
            (hContig i).mp (hEq ▸ hmem_affLine_left i j)
          have hj_in : l ≤ (perm j).val ∧ (perm j).val ≤ r :=
            (hContig j).mp (hEq ▸ hmem_affLine_right i j)
          rw [reverseIntervalPerm_lt_iff_of_both hr_lt hi_in hj_in]
          have hpij_lt : perm i < perm j := (hp_npar hnpij).mpr (hEq ▸ hHStar_notD)
          exact ⟨fun hji ↦ False.elim (lt_asymm hpij_lt hji),
            fun ⟨hne, _⟩ ↦ False.elim (hne hEq)⟩
        · have hnot_both : ¬ ((l ≤ (perm i).val ∧ (perm i).val ≤ r) ∧
              (l ≤ (perm j).val ∧ (perm j).val ≤ r)) := fun ⟨hi, hj⟩ ↦ by
            obtain ⟨-, heq⟩ := haffLine_eq_of_mem hij₀ hij.ne
              (hHStar_ij ▸ (hContig i).mpr hi) (hHStar_ij ▸ (hContig j).mpr hj)
            exact hEq (heq.trans hHStar_ij.symm)
          rw [reverseIntervalPerm_lt_iff_of_not_both hr_lt hnot_both, hp_npar hnpij]
          exact ⟨fun hd ↦ ⟨hEq, hd⟩, fun ⟨_, hd⟩ ↦ hd⟩
  let m : ℕ := affLines.card
  have hm_pos : 0 < m := Finset.card_pos.mpr haffLines_nonempty
  let SweepState : ℕ → Type := fun k ↦
    {st : Equiv.Perm (Fin n) × Finset (Finset (Fin n)) //
      SweepInv st.1 st.2 ∧ st.2.card = min k m}
  let stateSeq : ∀ k : ℕ, SweepState k := Nat.rec
    ⟨(1, ∅), hSweepInv_init, by simp⟩
    (fun k prev ↦
      if hk : k < m then
        let hlt : prev.val.2.card < affLines.card := by
          rw [prev.property.2, Nat.min_eq_left hk.le]; exact hk
        let step := hSweepStep prev.val.1 prev.val.2 prev.property.1 hlt
        let Hk := step.choose
        let lk := step.choose_spec.choose
        let rk := step.choose_spec.choose_spec.choose
        let hrk := step.choose_spec.choose_spec.choose_spec.choose
        let hspec := step.choose_spec.choose_spec.choose_spec.choose_spec
        ⟨(prev.val.1.trans (reverseIntervalPerm lk rk hrk), insert Hk prev.val.2),
          hspec.2.2.2.2,
          by
            rw [Finset.card_insert_of_notMem hspec.2.1, prev.property.2,
              Nat.min_eq_left hk.le, Nat.min_eq_left (Nat.succ_le_of_lt hk)]⟩
      else
        ⟨prev.val, prev.property.1, by
          have hge : m ≤ k := Nat.le_of_not_lt hk
          rw [prev.property.2, Nat.min_eq_right hge, Nat.min_eq_right (by omega)]⟩)
  let stepData : ∀ t : Fin m,
      {dat : Finset (Fin n) × ℕ × ℕ //
        ∃ hr : dat.2.2 < n,
          dat.1 ∈ affLines ∧ dat.1 ∉ (stateSeq t.val).val.2 ∧ dat.2.1 < dat.2.2 ∧
          (∀ i : Fin n, i ∈ dat.1 ↔
            dat.2.1 ≤ ((stateSeq t.val).val.1 i).val ∧
              ((stateSeq t.val).val.1 i).val ≤ dat.2.2) ∧
          (stateSeq (t.val + 1)).val =
            ((stateSeq t.val).val.1.trans (reverseIntervalPerm dat.2.1 dat.2.2 hr),
              insert dat.1 (stateSeq t.val).val.2)} := fun t ↦ by
    have hk : t.val < m := t.isLt
    have hlt : (stateSeq t.val).val.2.card < affLines.card := by
      rw [(stateSeq t.val).property.2, Nat.min_eq_left hk.le]; exact hk
    let step := hSweepStep (stateSeq t.val).val.1 (stateSeq t.val).val.2
        (stateSeq t.val).property.1 hlt
    let Hk := step.choose
    let lk := step.choose_spec.choose
    let rk := step.choose_spec.choose_spec.choose
    let hrk := step.choose_spec.choose_spec.choose_spec.choose
    let hspec := step.choose_spec.choose_spec.choose_spec.choose_spec
    refine ⟨(Hk, lk, rk), hrk, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, ?_⟩
    change ((if h : t.val < m then _ else _) : SweepState (t.val + 1)).val = _
    simp only [hk, ↓reduceDIte]
    rfl
  let eventLine : Fin m → Finset (Fin n) := fun t ↦ (stepData t).val.1
  let leftIdx : Fin m → ℕ := fun t ↦ (stepData t).val.2.1
  let rightIdx : Fin m → ℕ := fun t ↦ (stepData t).val.2.2
  have hright_lt : ∀ t : Fin m, rightIdx t < n := fun t ↦ (stepData t).property.choose
  have hlt_idx : ∀ t : Fin m, leftIdx t < rightIdx t :=
    fun t ↦ (stepData t).property.choose_spec.2.2.1
  have hperm_eq : ∀ k ≤ m,
      stepPermAux leftIdx rightIdx hright_lt k = (stateSeq k).val.1 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hklt : k < m := by omega
      let t : Fin m := ⟨k, hklt⟩
      obtain ⟨hrk, -, -, -, -, hseq_succ⟩ := (stepData t).property
      have h1 : (stateSeq (k + 1)).val.1 =
          (stateSeq k).val.1.trans (reverseIntervalPerm (leftIdx t) (rightIdx t) hrk) :=
        congrArg Prod.fst hseq_succ
      rw [stepPermAux_succ_of_lt leftIdx rightIdx hright_lt hklt, ih hklt.le, h1]
  have hinEvent_iff : ∀ (t : Fin m) (i : Fin n),
      (leftIdx t ≤ ((stepPermAux leftIdx rightIdx hright_lt t.val) i).val ∧
        ((stepPermAux leftIdx rightIdx hright_lt t.val) i).val ≤ rightIdx t) ↔
      i ∈ eventLine t := by
    intro t i
    rw [hperm_eq t.val t.isLt.le]
    exact ((stepData t).property.choose_spec.2.2.2.1 i).symm
  have hD_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ m → (stateSeq a).val.2 ⊆ (stateSeq b).val.2 := by
    intro a b hab hbm
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    induction d with
    | zero => simp
    | succ d ih =>
      have had_lt : a + d < m := by omega
      obtain ⟨_, -, -, -, -, hsucc⟩ := (stepData ⟨a + d, had_lt⟩).property
      have hD_succ : (stateSeq (a + d + 1)).val.2 =
          insert (eventLine ⟨a + d, had_lt⟩) (stateSeq (a + d)).val.2 :=
        congrArg Prod.snd hsucc
      rw [show a + (d + 1) = a + d + 1 by omega, hD_succ]
      exact (ih (by omega) (by omega)).trans (Finset.subset_insert _ _)
  have hevent_mem_D : ∀ (t : Fin m) {k : ℕ}, t.val < k → k ≤ m →
      eventLine t ∈ (stateSeq k).val.2 := by
    intro t k htk hkm
    obtain ⟨_, -, -, -, -, hsucc⟩ := (stepData t).property
    have hD_succ : (stateSeq (t.val + 1)).val.2 =
        insert (eventLine t) (stateSeq t.val).val.2 :=
      congrArg Prod.snd hsucc
    exact hD_mono htk hkm (hD_succ ▸ Finset.mem_insert_self _ _)
  have hevent_inj : Function.Injective eventLine := by
    intro t₁ t₂ hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : eventLine t₁ ∈ (stateSeq t₂.val).val.2 :=
        hevent_mem_D t₁ (Fin.lt_def.mp hlt) t₂.isLt.le
      rw [hEq] at hmem
      exact (stepData t₂).property.choose_spec.2.1 hmem
    · have hmem : eventLine t₂ ∈ (stateSeq t₁.val).val.2 :=
        hevent_mem_D t₂ (Fin.lt_def.mp hgt) t₁.isLt.le
      rw [← hEq] at hmem
      exact (stepData t₁).property.choose_spec.2.1 hmem
  have hDm_eq : (stateSeq m).val.2 = affLines := by
    apply Finset.eq_of_subset_of_card_le (stateSeq m).property.1.1
    rw [(stateSeq m).property.2, min_self]
  have hevent_surj : ∀ H ∈ affLines, ∃ t : Fin m, eventLine t = H := by
    intro H hH
    have hmem_k : ∀ k ≤ m, H ∈ (stateSeq k).val.2 → ∃ t : Fin m, t.val < k ∧ eventLine t = H := by
      intro k
      induction k with
      | zero => intro _ h; exact False.elim (Finset.notMem_empty H h)
      | succ k ih =>
        intro hk1 hmem
        have hklt : k < m := by omega
        obtain ⟨_, -, -, -, -, hsucc⟩ := (stepData ⟨k, hklt⟩).property
        have hD_succ : (stateSeq (k + 1)).val.2 =
            insert (eventLine ⟨k, hklt⟩) (stateSeq k).val.2 :=
          congrArg Prod.snd hsucc
        rw [hD_succ] at hmem
        rcases Finset.mem_insert.mp hmem with hEq | hprev
        · exact ⟨⟨k, hklt⟩, Nat.lt_succ_self k, hEq.symm⟩
        · obtain ⟨t, htk, htEq⟩ := ih hklt.le hprev
          exact ⟨t, lt_trans htk (Nat.lt_succ_self k), htEq⟩
    obtain ⟨t, _, htEq⟩ := hmem_k m le_rfl (hDm_eq.symm ▸ hH)
    exact ⟨t, htEq⟩
  let W : WiringDiagram n :=
    { two_le := hn
      slope := slope
      slope_antitone := hslope_antitone
      numEvents := m
      pos_numEvents := hm_pos
      leftIdx := leftIdx
      rightIdx := rightIdx
      lt_idx := hlt_idx
      rightIdx_lt := hright_lt
      parallel_disjoint := fun t i j hsl hi hj ↦ by
        by_contra hne
        have hpij : parG i j := hslope_eq_iff.mp hsl
        have hHt_aff : eventLine t ∈ affLines := (stepData t).property.choose_spec.1
        obtain ⟨u, v, huv, hEq⟩ := haffLines_spec.mp hHt_aff
        obtain ⟨hnp, -⟩ := haffLine_eq_of_mem huv hne
          (hEq ▸ (hinEvent_iff t i).mp hi) (hEq ▸ (hinEvent_iff t j).mp hj)
        exact hnp hpij
      existsUnique_crossing := fun i j hsl_ne ↦ by
        have hnp : ¬ parG i j := fun hp ↦ hsl_ne (hslope_eq_iff.mpr hp)
        have hij_ne : i ≠ j := fun h ↦ hnp (h ▸ hpar_refl i)
        obtain ⟨t₀, ht₀_eq⟩ := hevent_surj (affLine i j) (haffLines_spec.mpr ⟨i, j, hnp, rfl⟩)
        refine ⟨t₀, ?_, fun t ⟨hi, hj⟩ ↦ ?_⟩
        · dsimp only
          rw [hinEvent_iff, hinEvent_iff, ht₀_eq]
          exact ⟨hmem_affLine_left i j, hmem_affLine_right i j⟩
        · apply hevent_inj
          have hHt_aff : eventLine t ∈ affLines := (stepData t).property.choose_spec.1
          obtain ⟨u, v, huv, hEq⟩ := haffLines_spec.mp hHt_aff
          obtain ⟨-, heq_ij⟩ := haffLine_eq_of_mem huv hij_ne
            (hEq ▸ (hinEvent_iff t i).mp hi) (hEq ▸ (hinEvent_iff t j).mp hj)
          exact hEq.trans (heq_ij.symm.trans ht₀_eq.symm) }
  have hW_inEvent : ∀ (t : Fin m) (i : Fin n), W.inEvent t i ↔ i ∈ eventLine t :=
    hinEvent_iff
  have hW_slope : ∀ i : Fin n, W.slope i = slope i := fun _ ↦ rfl
  let setOfVertex : W.VertexIndex → Set (Fin (n + 1)) := fun v ↦
    Sum.elim (fun t ↦ Fin.castSucc '' (eventLine t : Set (Fin n)))
      (fun s ↦ insert g (Fin.castSucc '' {i : Fin n | slope i = s.val})) v
  have hsetOfVertex_isHyp : ∀ v : W.VertexIndex, χ.toMatroid.IsHyperplane (setOfVertex v) := by
    intro v
    rw [isHyperplane_iff_exists_lineSet χ hsimple]
    rcases v with ⟨tval, htlt⟩ | ⟨s, ⟨i, rfl⟩⟩
    · let t : Fin m := ⟨tval, htlt⟩
      have hHt_aff : eventLine t ∈ affLines := (stepData t).property.choose_spec.1
      obtain ⟨u, w, huw, hEq⟩ := haffLines_spec.mp hHt_aff
      refine ⟨u.castSucc, w.castSucc, Fin.castSucc_inj.not.mpr fun h ↦ huw (h ▸ hpar_refl u), ?_⟩
      change Fin.castSucc '' (eventLine t : Set (Fin n)) = _
      ext x
      by_cases hx : x = Fin.last n
      · rw [hx]
        simp only [Set.mem_image, Finset.mem_coe, mem_lineSet_iff]
        constructor
        · rintro ⟨k, -, hk⟩
          exact False.elim ((Fin.castSucc_lt_last k).ne hk)
        · intro hz
          exact False.elim (huw hz)
      · let k : Fin n := ⟨x.val, by
          have := x.isLt
          have : x.val ≠ n := fun h ↦ hx (Fin.ext h)
          omega⟩
        have hxk : x = k.castSucc := Fin.ext rfl
        rw [hxk]
        simp only [Set.mem_image, Finset.mem_coe, Fin.castSucc_inj,
          exists_eq_right, hEq, affLine, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_lineSet_iff]
    · refine ⟨i.castSucc, g, (Fin.castSucc_lt_last i).ne, ?_⟩
      ext x
      by_cases hx : x = Fin.last n
      · rw [hx]
        simp [setOfVertex, g, mem_lineSet_right]
      · let k : Fin n := ⟨x.val, by
          have := x.isLt
          have : x.val ≠ n := fun h ↦ hx (Fin.ext h)
          omega⟩
        have hxk : x = k.castSucc := Fin.ext rfl
        rw [hxk]
        simp only [setOfVertex, Sum.elim_inr, g, Set.mem_insert_iff, (Fin.castSucc_lt_last k).ne,
          false_or, Set.mem_image, Set.mem_ofPred_eq, Fin.castSucc_inj, exists_eq_right,
          hW_slope, hslope_eq_iff, parG, mem_lineSet_iff]
        rw [chi3_swap01 χ i.castSucc k.castSucc (Fin.last n),
          chi3_swap12 χ i.castSucc k.castSucc (Fin.last n), SignType.neg_eq_zero_iff]
  have hsetOfVertex_bij : Function.Bijective
      (fun v : W.VertexIndex ↦
        (⟨setOfVertex v, hsetOfVertex_isHyp v⟩ :
          ↥{H : Set (Fin (n + 1)) | χ.toMatroid.IsHyperplane H})) := by
    refine ⟨?_, ?_⟩
    · rintro (t₁ | s₁) (t₂ | s₂) hEq
      · have hS := congrArg Subtype.val hEq
        apply congrArg Sum.inl (hevent_inj _)
        ext k
        have hmem := Set.ext_iff.mp hS k.castSucc
        simpa [setOfVertex, Fin.castSucc_inj] using hmem
      · have hS := Set.ext_iff.mp (congrArg Subtype.val hEq) g
        simp only [setOfVertex, Sum.elim_inl, Sum.elim_inr, Set.mem_image, Finset.mem_coe,
          Set.mem_insert_iff, true_or, iff_true] at hS
        obtain ⟨k, _, hk⟩ := hS
        exact False.elim ((Fin.castSucc_lt_last k).ne hk)
      · have hS := Set.ext_iff.mp (congrArg Subtype.val hEq) g
        simp only [setOfVertex, Sum.elim_inl, Sum.elim_inr, Set.mem_image, Finset.mem_coe,
          Set.mem_insert_iff, true_or, true_iff] at hS
        obtain ⟨k, _, hk⟩ := hS
        exact False.elim ((Fin.castSucc_lt_last k).ne hk)
      · obtain ⟨i₁, hi₁⟩ := s₁.property
        have hS := Set.ext_iff.mp (congrArg Subtype.val hEq) i₁.castSucc
        rw [hW_slope] at hi₁
        simp only [setOfVertex, Sum.elim_inr, g, Set.mem_insert_iff, (Fin.castSucc_lt_last i₁).ne,
          false_or, Set.mem_image, Set.mem_ofPred_eq, Fin.castSucc_inj, exists_eq_right, hi₁,
          true_iff] at hS
        exact congrArg Sum.inr (Subtype.ext hS)
    · rintro ⟨H, hH⟩
      obtain ⟨a, b, hab, rfl⟩ := (isHyperplane_iff_exists_lineSet χ hsimple).mp hH
      by_cases hg_in : g ∈ lineSet χ a b
      · have hex_i : ∃ i : Fin n, i.castSucc ∈ lineSet χ a b := by
          cases a using Fin.lastCases with
          | cast i => exact ⟨i, mem_lineSet_left χ i.castSucc b⟩
          | last =>
            cases b using Fin.lastCases with
            | last => exact False.elim (hab rfl)
            | cast j => exact ⟨j, mem_lineSet_right χ (Fin.last n) j.castSucc⟩
        obtain ⟨i, hi_in⟩ := hex_i
        have hls_eq : lineSet χ a b = lineSet χ i.castSucc g :=
          lineSet_eq_of_mem χ hsimple hab (Fin.castSucc_lt_last i).ne hi_in hg_in
        refine ⟨Sum.inr ⟨slope i, ⟨i, rfl⟩⟩, Subtype.ext ?_⟩
        dsimp only
        rw [hls_eq]
        ext x
        by_cases hx : x = Fin.last n
        · rw [hx]; simp [setOfVertex, g, mem_lineSet_right]
        · let k : Fin n := ⟨x.val, by
            have := x.isLt
            have : x.val ≠ n := fun h ↦ hx (Fin.ext h)
            omega⟩
          have hxk : x = k.castSucc := Fin.ext rfl
          rw [hxk]
          simp only [setOfVertex, Sum.elim_inr, g, Set.mem_insert_iff, (Fin.castSucc_lt_last k).ne,
            false_or, Set.mem_image, Set.mem_ofPred_eq, Fin.castSucc_inj, exists_eq_right,
            hslope_eq_iff, parG, mem_lineSet_iff]
          rw [chi3_swap01 χ i.castSucc k.castSucc (Fin.last n),
            chi3_swap12 χ i.castSucc k.castSucc (Fin.last n), SignType.neg_eq_zero_iff]
      · cases a using Fin.lastCases with
        | last => exact False.elim (hg_in (mem_lineSet_left χ g b))
        | cast i =>
          cases b using Fin.lastCases with
          | last => exact False.elim (hg_in (mem_lineSet_right χ i.castSucc g))
          | cast j =>
            have hnp : ¬ parG i j := hg_in
            obtain ⟨t, ht_eq⟩ := hevent_surj (affLine i j) (haffLines_spec.mpr ⟨i, j, hnp, rfl⟩)
            refine ⟨Sum.inl t, Subtype.ext ?_⟩
            dsimp only
            ext x
            cases x using Fin.lastCases with
            | last =>
              simp only [setOfVertex, Sum.elim_inl, Set.mem_image, Finset.mem_coe, mem_lineSet_iff]
              exact ⟨fun ⟨k, _, hk⟩ ↦ False.elim ((Fin.castSucc_lt_last k).ne hk),
                fun hz ↦ False.elim (hg_in hz)⟩
            | cast k =>
              simp [setOfVertex, Fin.castSucc_inj, ht_eq, affLine, mem_lineSet_iff]
  let vToH : W.VertexIndex ≃ ↥{H : Set (Fin (n + 1)) | χ.toMatroid.IsHyperplane H} :=
    Equiv.ofBijective _ hsetOfVertex_bij
  -- Transport hyperplanes between `χ₀.toMatroid` and `χ.toMatroid` via `eL`
  have hlineSet_img : ∀ a b : Fin (n + 1),
      eL '' lineSet χ₀ a b = lineSet χ (eL a) (eL b) := by
    intro a b
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hzero_iff a b x).mpr hx
    · intro hy
      refine ⟨eL.symm y, ?_, eL.apply_symm_apply y⟩
      apply (hzero_iff a b (eL.symm y)).mp
      rwa [eL.apply_symm_apply]
  have hisHyp_img : ∀ H : Set (Fin (n + 1)),
      χ₀.toMatroid.IsHyperplane H ↔ χ.toMatroid.IsHyperplane (eL '' H) := by
    intro H
    rw [isHyperplane_iff_exists_lineSet χ₀ hsimple₀, isHyperplane_iff_exists_lineSet χ hsimple]
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      exact ⟨eL a, eL b, eL.injective.ne hab, hlineSet_img a b⟩
    · rintro ⟨a', b', hab', hEq⟩
      refine ⟨eL.symm a', eL.symm b', eL.symm.injective.ne hab', ?_⟩
      apply Set.image_injective.mpr eL.injective
      rw [hEq, hlineSet_img, eL.apply_symm_apply, eL.apply_symm_apply]
  let eMapH : ↥{H : Set (Fin (n + 1)) | χ₀.toMatroid.IsHyperplane H} ≃
      ↥{H : Set (Fin (n + 1)) | χ.toMatroid.IsHyperplane H} :=
    { toFun := fun H ↦ ⟨eL '' H.val, (hisHyp_img H.val).mp H.property⟩
      invFun := fun H' ↦ ⟨eL.symm '' H'.val, (hisHyp_img _).mpr (by
        have hEq : eL '' (eL.symm '' H'.val) = H'.val := by
          ext y; simp
        rw [hEq]; exact H'.property)⟩
      left_inv := fun H ↦ Subtype.ext (by ext x; simp)
      right_inv := fun H' ↦ Subtype.ext (by ext y; simp) }
  let eH : ↥{H : Set (Fin (n + 1)) | χ₀.toMatroid.IsHyperplane H} ≃ W.VertexIndex :=
    eMapH.trans vToH.symm
  refine ⟨W, eL, eH, fun x H ↦ ?_⟩
  have hmem_eMap : x ∈ H.val ↔ eL x ∈ (eMapH H).val :=
    ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hEq⟩ ↦ eL.injective hEq ▸ hy⟩
  have hv_eq : (vToH (eH H)).val = (eMapH H).val :=
    congrArg Subtype.val (vToH.apply_symm_apply (eMapH H))
  rw [hmem_eMap, ← hv_eq]
  change eL x ∈ setOfVertex (eH H) ↔ _
  rcases eH H with t | s
  · simp only [setOfVertex, Sum.elim_inl, Set.mem_image, Finset.mem_coe, ← hW_inEvent t]
    exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨i, hx.symm, hi⟩, fun ⟨i, hx, hi⟩ ↦ ⟨i, hi, hx.symm⟩⟩
  · simp only [setOfVertex, Sum.elim_inr, g, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq,
      hW_slope]
    exact or_congr Iff.rfl
      ⟨fun ⟨i, hs, hx⟩ ↦ ⟨i, hx.symm, hs⟩, fun ⟨i, hx, hs⟩ ↦ ⟨i, hs, hx.symm⟩⟩

/-- Concrete `Fin 3` non-vacuity witness for
`LineArrangement.exists_wiringDiagram_of_simple_chirotope`. -/
theorem exists_wiringDiagram_vectorChirotope_id3 :
    let χ₀ : OrientedMatroid.Chirotope (Fin 3) 3 :=
      OrientedMatroid.vectorChirotope (1 : Matrix (Fin 3) (Fin 3) ℚ) (by simp)
    ∃ (W : WiringDiagram 2)
      (eL : Fin 3 ≃ Fin 3)
      (eH : ↥{H : Set (Fin 3) | χ₀.toMatroid.IsHyperplane H} ≃ W.VertexIndex),
      ∀ (x : Fin 3) (H : ↥{H : Set (Fin 3) | χ₀.toMatroid.IsHyperplane H}),
        x ∈ H.val ↔
          match eH H with
          | Sum.inl t => ∃ i : Fin 2, eL x = i.castSucc ∧ W.inEvent t i
          | Sum.inr s =>
              eL x = Fin.last 2 ∨ ∃ i : Fin 2, eL x = i.castSucc ∧ W.slope i = s.val := by
  intro χ₀
  obtain ⟨W, eL, eH, hinc⟩ :=
    exists_wiringDiagram_of_simple_chirotope (le_rfl : 2 ≤ 2) χ₀ (simple_of_fin3_chirotope χ₀)
  refine ⟨W, eL, eH, fun x H ↦ ?_⟩
  rcases h : eH H with t | s
  · simpa [h] using hinc x H
  · simpa [h] using hinc x H

end SweepConstruction

end LineArrangement

end
