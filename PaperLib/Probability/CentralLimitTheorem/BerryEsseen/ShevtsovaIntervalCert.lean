module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Tactic
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.ShevtsovaIntervalEngine

/-!
# Certified Interval Partition Proofs for Shevtsova's Berry–Esseen Constant

This module verifies the finite branch-and-bound interval partitions covering the complementary
intermediate regime `β₃ / √n < 114 / 100` and `(β₃ + 1) / √n > 3 / 10` for all `n ≥ 1`, using
kernel-checked `decide` evaluations of `checkTree1D` (`1 ≤ n ≤ 12`) and `checkTree2D` (`n ≥ 13`),
and combines them with `ShevtsovaIntervalEngine` to establish Shevtsova's `0.4748` Berry–Esseen
constant across the entire intermediate regime under standard Lean axioms.

## Main results

In `PaperLib.Probability.CentralLimitTheorem.BerryEsseen`:
* `abs_cdf_sub_cdf_gaussianReal_le_shevtsova_of_eps_lt_of_tau_gt`

## References

* H. Prawitz, *Limits for a distribution, if the characteristic function is given in a finite
  domain*, Scand. Actuar. J. 1972(2), 138–154.
* V. Yu. Korolev and I. G. Shevtsova, *A new moment-type estimate of the closeness of
  characteristic functions and its application to the Berry–Esseen inequality*,
  Theory Probab. Appl. 56(4) (2012), 682–711.
* I. G. Shevtsova, *On the absolute constants in the Berry–Esseen-type inequalities*,
  Dokl. Math. 89(3) (2014), 378–381.
-/

public section

open MeasureTheory ProbabilityTheory
open PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment

namespace PaperLib.Probability.CentralLimitTheorem.BerryEsseen

private lemma checkTree1D_split_true {n lLo mid lHi : ℕ} {l r : Tree1D}
    (h1 : lLo ≤ mid) (h2 : mid ≤ lHi)
    (hl : checkTree1D n lLo mid l = true) (hr : checkTree1D n mid lHi r = true) :
    checkTree1D n lLo lHi (.split mid l r) = true := by
  simp [h1, h2, hl, hr]

private lemma checkTree2D_splitTau_true {nMin tLo mid tHi lLo lHi : ℕ} {l r : Tree2D}
    (h1 : tLo ≤ mid) (h2 : mid ≤ tHi)
    (hl : checkTree2D nMin tLo mid lLo lHi l = true)
    (hr : checkTree2D nMin mid tHi lLo lHi r = true) :
    checkTree2D nMin tLo tHi lLo lHi (.splitTau mid l r) = true := by
  simp [h1, h2, hl, hr]

private lemma checkTree2D_splitLam_true {nMin tLo tHi lLo mid lHi : ℕ} {l r : Tree2D}
    (h1 : lLo ≤ mid) (h2 : mid ≤ lHi)
    (hl : checkTree2D nMin tLo tHi lLo mid l = true)
    (hr : checkTree2D nMin tLo tHi mid lHi r = true) :
    checkTree2D nMin tLo tHi lLo lHi (.splitLam mid l r) = true := by
  simp [h1, h2, hl, hr]

private def tree1D_n1 : Tree1D :=
  .split 938596
    (.split 907894 (.leaf 500000) (.leaf 500000))
    (.split 969298 (.leaf 500000) (.leaf 450000))

private lemma checkTree1D_n1_ok : checkTree1D 1 877192 1000000 tree1D_n1 = true := by
  decide +kernel

private def treeFixed1 : Tree1D :=
  tree1D_n1

private lemma checkTreeFixed1_ok : checkTree1D 1 877192 1000000 treeFixed1 = true :=
  checkTree1D_n1_ok

private def tree1D_n2L : Tree1D :=
  .split 715201
    (.leaf 450000)
    (.split 762667
       (.leaf 450000)
       (.split 786400 (.leaf 400000) (.split 798267 (.leaf 400000) (.leaf 400000))))

private lemma checkTree1D_n2L_ok : checkTree1D 2 620268 810134 tree1D_n2L = true := by
  decide +kernel

private def tree1D_n2RL : Tree1D :=
  .split 857600
    (.split 833867
       (.split 822000 (.leaf 400000) (.leaf 400000))
       (.split 845733 (.leaf 425000) (.leaf 425000)))
    (.split 881333
       (.split 869466
          (.split 863533 (.leaf 400000) (.leaf 400000))
          (.split 875399 (.leaf 400000) (.leaf 400000)))
       (.split 893200
          (.split 887266 (.leaf 400000) (.leaf 400000))
          (.split 899133 (.leaf 400000) (.leaf 400000))))

private lemma checkTree1D_n2RL_ok : checkTree1D 2 810134 905067 tree1D_n2RL = true := by
  decide +kernel

private def tree1D_n2RR : Tree1D :=
  .split 952533
    (.split 928800
       (.split 916933
          (.split 911000 (.leaf 400000) (.leaf 400000))
          (.split 922866 (.leaf 400000) (.leaf 400000)))
       (.split 940666 (.leaf 400000) (.leaf 400000)))
    (.split 976266 (.split 964399 (.leaf 400000) (.leaf 400000)) (.leaf 400000))

private lemma checkTree1D_n2RR_ok : checkTree1D 2 905067 1000000 tree1D_n2RR = true := by
  decide +kernel

private def treeFixed2 : Tree1D :=
  (.split 810134 tree1D_n2L (.split 905067 tree1D_n2RL tree1D_n2RR))

private lemma checkTreeFixed2_ok : checkTree1D 2 620268 1000000 treeFixed2 = true :=
 
    (checkTree1D_split_true (by decide) (by decide) checkTree1D_n2L_ok
      (checkTree1D_split_true (by decide) (by decide) checkTree1D_n2RL_ok checkTree1D_n2RR_ok))

private def tree1D_n3L : Tree1D :=
  .split 629835
    (.split 568141 (.leaf 400000) (.leaf 400000))
    (.split 691529 (.leaf 425000) (.split 722376 (.leaf 400000) (.leaf 400000)))

private lemma checkTree1D_n3L_ok : checkTree1D 3 506447 753223 tree1D_n3L = true := by
  decide +kernel

private def tree1D_n3RLL : Tree1D :=
  .split 784070
    (.split 768646 (.leaf 400000) (.leaf 400000))
    (.split 799493
       (.split 791781 (.leaf 400000) (.leaf 400000))
       (.split 807205 (.leaf 400000) (.leaf 400000)))

private lemma checkTree1D_n3RLL_ok : checkTree1D 3 753223 814917 tree1D_n3RLL = true := by
  decide +kernel

private def tree1D_n3RLR : Tree1D :=
  .split 845764
    (.split 830340
       (.split 822628 (.leaf 400000) (.leaf 400000))
       (.split 838052 (.leaf 400000) (.leaf 400000)))
    (.split 861187
       (.split 853475 (.leaf 400000) (.leaf 400000))
       (.split 868899 (.leaf 400000) (.leaf 400000)))

private lemma checkTree1D_n3RLR_ok : checkTree1D 3 814917 876611 tree1D_n3RLR = true := by
  decide +kernel

private def tree1D_n3RR : Tree1D :=
  .split 938305
    (.split 907458
       (.split 892034 (.split 884322 (.leaf 350000) (.leaf 350000)) (.leaf 375000))
       (.split 922881 (.leaf 400000) (.leaf 350000)))
    (.split 969152 (.split 953728 (.leaf 350000) (.leaf 350000)) (.leaf 350000))

private lemma checkTree1D_n3RR_ok : checkTree1D 3 876611 1000000 tree1D_n3RR = true := by
  decide +kernel

private def treeFixed3 : Tree1D :=
  (.split 753223 tree1D_n3L (.split 876611 (.split 814917 tree1D_n3RLL tree1D_n3RLR) tree1D_n3RR))

private lemma checkTreeFixed3_ok : checkTree1D 3 506447 1000000 treeFixed3 = true :=
 
    (checkTree1D_split_true (by decide) (by decide) checkTree1D_n3L_ok
      (checkTree1D_split_true (by decide) (by decide)
        (checkTree1D_split_true (by decide) (by decide) checkTree1D_n3RLL_ok checkTree1D_n3RLR_ok)
      checkTree1D_n3RR_ok))

private def tree1D_n4L : Tree1D :=
  .split 578947
    (.split 508771 (.leaf 500000) (.leaf 450000))
    (.split 649122
       (.split 614034 (.leaf 400000) (.leaf 400000))
       (.split 684210 (.leaf 400000) (.leaf 400000)))

private lemma checkTree1D_n4L_ok : checkTree1D 4 438596 719298 tree1D_n4L = true := by
  decide +kernel

private def tree1D_n4RL : Tree1D :=
  .split 789473
    (.split 754385
       (.split 736841 (.leaf 400000) (.leaf 400000))
       (.split 771929 (.leaf 350000) (.leaf 350000)))
    (.split 824561
       (.split 807017 (.leaf 350000) (.leaf 350000))
       (.split 842105 (.leaf 350000) (.leaf 350000)))

private lemma checkTree1D_n4RL_ok : checkTree1D 4 719298 859649 tree1D_n4RL = true := by
  decide +kernel

private def tree1D_n4RR : Tree1D :=
  .split 929824
    (.split 894736
       (.split 877192 (.leaf 350000) (.leaf 350000))
       (.split 912280 (.leaf 350000) (.leaf 350000)))
    (.split 964912 (.split 947368 (.leaf 350000) (.leaf 350000)) (.leaf 350000))

private lemma checkTree1D_n4RR_ok : checkTree1D 4 859649 1000000 tree1D_n4RR = true := by
  decide +kernel

private def treeFixed4 : Tree1D :=
  (.split 719298 tree1D_n4L (.split 859649 tree1D_n4RL tree1D_n4RR))

private lemma checkTreeFixed4_ok : checkTree1D 4 438596 1000000 treeFixed4 = true :=
 
    (checkTree1D_split_true (by decide) (by decide) checkTree1D_n4L_ok
      (checkTree1D_split_true (by decide) (by decide) checkTree1D_n4RL_ok checkTree1D_n4RR_ok))

private def tree1D_n5L : Tree1D :=
  .split 544219
    (.split 468255 (.leaf 450000) (.leaf 450000))
    (.split 620182 (.leaf 400000) (.split 658164 (.leaf 400000) (.leaf 400000)))

private lemma checkTree1D_n5L_ok : checkTree1D 5 392292 696146 tree1D_n5L = true := by
  decide +kernel

private def tree1D_n5RL : Tree1D :=
  .split 772109
    (.split 734127 (.leaf 350000) (.split 753118 (.leaf 350000) (.leaf 350000)))
    (.split 810091
       (.split 791100 (.leaf 350000) (.leaf 350000))
       (.split 829082 (.leaf 350000) (.leaf 350000)))

private lemma checkTree1D_n5RL_ok : checkTree1D 5 696146 848073 tree1D_n5RL = true := by
  decide +kernel

private def tree1D_n5RR : Tree1D :=
  .split 924036
    (.split 886054
       (.split 867063 (.leaf 350000) (.leaf 350000))
       (.split 905045 (.leaf 350000) (.leaf 350000)))
    (.split 962018 (.leaf 350000) (.leaf 350000))

private lemma checkTree1D_n5RR_ok : checkTree1D 5 848073 1000000 tree1D_n5RR = true := by
  decide +kernel

private def treeFixed5 : Tree1D :=
  (.split 696146 tree1D_n5L (.split 848073 tree1D_n5RL tree1D_n5RR))

private lemma checkTreeFixed5_ok : checkTree1D 5 392292 1000000 treeFixed5 = true :=
 
    (checkTree1D_split_true (by decide) (by decide) checkTree1D_n5L_ok
      (checkTree1D_split_true (by decide) (by decide) checkTree1D_n5RL_ok checkTree1D_n5RR_ok))

private def tree1D_n6L : Tree1D :=
  .split 518584
    (.split 438348 (.leaf 450000) (.leaf 450000))
    (.split 598820 (.leaf 400000) (.split 638938 (.leaf 350000) (.leaf 350000)))

private lemma checkTree1D_n6L_ok : checkTree1D 6 358112 679056 tree1D_n6L = true := by
  decide +kernel

private def tree1D_n6R : Tree1D :=
  .split 839528
    (.split 759292
       (.split 719174 (.leaf 350000) (.leaf 350000))
       (.split 799410
          (.split 779351 (.leaf 350000) (.leaf 350000))
          (.split 819469 (.leaf 350000) (.leaf 350000))))
    (.split 919764
       (.split 879646
          (.split 859587 (.leaf 350000) (.leaf 350000))
          (.split 899705 (.leaf 350000) (.leaf 350000)))
       (.split 959882 (.leaf 350000) (.leaf 350000)))

private lemma checkTree1D_n6R_ok : checkTree1D 6 679056 1000000 tree1D_n6R = true := by
  decide +kernel

private def treeFixed6 : Tree1D :=
  (.split 679056 tree1D_n6L tree1D_n6R)

private lemma checkTreeFixed6_ok : checkTree1D 6 358112 1000000 treeFixed6 = true :=
  (checkTree1D_split_true (by decide) (by decide) checkTree1D_n6L_ok checkTree1D_n6R_ok)

private def tree1D_n7L : Tree1D :=
  .split 498660
    (.split 415103 (.leaf 450000) (.leaf 400000))
    (.split 582216 (.leaf 400000) (.split 623994 (.leaf 350000) (.leaf 350000)))

private lemma checkTree1D_n7L_ok : checkTree1D 7 331547 665773 tree1D_n7L = true := by
  decide +kernel

private def tree1D_n7R : Tree1D :=
  .split 832886
    (.split 749329
       (.split 707551 (.leaf 350000) (.leaf 350000))
       (.split 791107 (.leaf 350000) (.leaf 300000)))
    (.split 916443
       (.split 874664 (.leaf 300000) (.leaf 300000))
       (.split 958221 (.leaf 300000) (.leaf 300000)))

private lemma checkTree1D_n7R_ok : checkTree1D 7 665773 1000000 tree1D_n7R = true := by
  decide +kernel

private def treeFixed7 : Tree1D :=
  (.split 665773 tree1D_n7L tree1D_n7R)

private lemma checkTreeFixed7_ok : checkTree1D 7 331547 1000000 treeFixed7 = true :=
  (checkTree1D_split_true (by decide) (by decide) checkTree1D_n7L_ok checkTree1D_n7R_ok)

private def tree1D_n8L : Tree1D :=
  .split 482600
    (.split 396367 (.leaf 450000) (.leaf 400000))
    (.split 568833 (.leaf 400000) (.split 611950 (.leaf 350000) (.leaf 350000)))

private lemma checkTree1D_n8L_ok : checkTree1D 8 310134 655067 tree1D_n8L = true := by
  decide +kernel

private def tree1D_n8R : Tree1D :=
  .split 827533
    (.split 741300
       (.split 698183 (.leaf 350000) (.leaf 350000))
       (.split 784416 (.leaf 300000) (.leaf 300000)))
    (.split 913766
       (.split 870649 (.leaf 300000) (.leaf 300000))
       (.split 956883 (.leaf 300000) (.leaf 300000)))

private lemma checkTree1D_n8R_ok : checkTree1D 8 655067 1000000 tree1D_n8R = true := by
  decide +kernel

private def treeFixed8 : Tree1D :=
  (.split 655067 tree1D_n8L tree1D_n8R)

private lemma checkTreeFixed8_ok : checkTree1D 8 310134 1000000 treeFixed8 = true :=
  (checkTree1D_split_true (by decide) (by decide) checkTree1D_n8L_ok checkTree1D_n8R_ok)

private def tree1D_n9 : Tree1D :=
  .split 646198
    (.split 469297
       (.split 380847 (.leaf 450000) (.leaf 400000))
       (.split 557747 (.leaf 350000) (.leaf 350000)))
    (.split 823099
       (.split 734648
          (.split 690423 (.leaf 350000) (.leaf 300000))
          (.split 778873 (.leaf 300000) (.leaf 300000)))
       (.split 911549
          (.split 867324 (.leaf 300000) (.leaf 300000))
          (.split 955774 (.leaf 300000) (.leaf 300000))))

private lemma checkTree1D_n9_ok : checkTree1D 9 292397 1000000 tree1D_n9 = true := by
  decide +kernel

private def treeFixed9 : Tree1D :=
  tree1D_n9

private lemma checkTreeFixed9_ok : checkTree1D 9 292397 1000000 treeFixed9 = true :=
  checkTree1D_n9_ok

private def tree1D_n10 : Tree1D :=
  .split 638696
    (.split 458044
       (.split 367718 (.leaf 450000) (.leaf 400000))
       (.split 548370 (.leaf 350000) (.leaf 350000)))
    (.split 819348
       (.split 729022
          (.split 683859 (.leaf 300000) (.leaf 300000))
          (.split 774185 (.leaf 300000) (.leaf 300000)))
       (.split 909674
          (.split 864511 (.leaf 300000) (.leaf 300000))
          (.split 954837 (.leaf 300000) (.leaf 300000))))

private lemma checkTree1D_n10_ok : checkTree1D 10 277392 1000000 tree1D_n10 = true := by
  decide +kernel

private def treeFixed10 : Tree1D :=
  tree1D_n10

private lemma checkTreeFixed10_ok : checkTree1D 10 277392 1000000 treeFixed10 = true :=
  checkTree1D_n10_ok

private def tree1D_n11 : Tree1D :=
  .split 632241
    (.split 448362
       (.split 356422 (.leaf 450000) (.leaf 400000))
       (.split 540301 (.leaf 350000) (.leaf 350000)))
    (.split 816120
       (.split 724180 (.leaf 300000) (.split 770150 (.leaf 300000) (.leaf 300000)))
       (.split 908060
          (.split 862090 (.leaf 300000) (.leaf 300000))
          (.split 954030 (.leaf 300000) (.leaf 300000))))

private lemma checkTree1D_n11_ok : checkTree1D 11 264483 1000000 tree1D_n11 = true := by
  decide +kernel

private def treeFixed11 : Tree1D :=
  tree1D_n11

private lemma checkTreeFixed11_ok : checkTree1D 11 264483 1000000 treeFixed11 = true :=
  checkTree1D_n11_ok

private def tree1D_n12 : Tree1D :=
  .split 626611
    (.split 439917
       (.split 346570 (.leaf 450000) (.leaf 400000))
       (.split 533264 (.leaf 350000) (.leaf 350000)))
    (.split 813305
       (.split 719958 (.leaf 300000) (.split 766631 (.leaf 300000) (.leaf 300000)))
       (.split 906652
          (.split 859978 (.leaf 300000) (.leaf 300000))
          (.split 953326 (.leaf 300000) (.leaf 300000))))

private lemma checkTree1D_n12_ok : checkTree1D 12 253223 1000000 tree1D_n12 = true := by
  decide +kernel

private def treeFixed12 : Tree1D :=
  tree1D_n12

private lemma checkTreeFixed12_ok : checkTree1D 12 253223 1000000 treeFixed12 = true :=
  checkTree1D_n12_ok

private def tree2D_largeLLL : Tree2D :=
  .splitTau 795000
    (.splitLam 125000 (.leaf 350000) (.splitTau 547500 (.leaf 300000) (.leaf 300000)))
    (.splitLam 125000 (.leaf 400000) (.splitTau 1042500 (.leaf 300000) (.leaf 350000)))

private lemma checkTree2D_largeLLL_ok :
    checkTree2D 13 300000 1290000 0 250000 tree2D_largeLLL = true := by
  decide +kernel

private def tree2D_largeLLRL : Tree2D :=
  .splitLam 375000
    (.splitTau 547500 (.leaf 300000) (.leaf 300000))
    (.splitTau 547500
       (.leaf 300000)
       (.splitLam 437500 (.leaf 350000) (.splitTau 671250 (.leaf 300000) (.leaf 300000))))

private lemma checkTree2D_largeLLRL_ok :
    checkTree2D 13 300000 795000 250000 500000 tree2D_largeLLRL = true := by
  decide +kernel

private def tree2D_largeLLRR : Tree2D :=
  .splitLam 375000
    (.splitTau 1042500 (.leaf 400000) (.leaf 400000))
    (.splitTau 1042500
       (.splitLam 437500
          (.splitTau 918750 (.leaf 300000) (.leaf 300000))
          (.splitTau 918750 (.leaf 300000) (.leaf 300000)))
       (.leaf 300000))

private lemma checkTree2D_largeLLRR_ok :
    checkTree2D 13 795000 1290000 250000 500000 tree2D_largeLLRR = true := by
  decide +kernel

private def tree2D_largeLR : Tree2D :=
  .splitLam 250000
    (.leaf 500000)
    (.splitTau 1785000 (.splitLam 375000 (.leaf 450000) (.leaf 300000)) (.cantelli))

private lemma checkTree2D_largeLR_ok :
    checkTree2D 13 1290000 2280000 0 500000 tree2D_largeLR = true := by
  decide +kernel

private def tree2D_largeRLLLL : Tree2D :=
  .splitTau 547500
    (.splitLam 562500 (.leaf 300000) (.splitTau 423750 (.leaf 300000) (.leaf 300000)))
    (.splitLam 562500
       (.splitTau 671250 (.leaf 300000) (.leaf 300000))
       (.splitTau 671250 (.leaf 300000) (.splitLam 593750 (.leaf 300000) (.leaf 300000))))

private lemma checkTree2D_largeRLLLL_ok :
    checkTree2D 13 300000 795000 500000 625000 tree2D_largeRLLLL = true := by
  decide +kernel

private def tree2D_largeRLLLRL : Tree2D :=
  .splitLam 687500
    (.splitTau 423750 (.leaf 300000) (.leaf 300000))
    (.splitTau 423750
       (.leaf 300000)
       (.splitLam 718750 (.leaf 300000) (.splitTau 485625 (.leaf 300000) (.leaf 300000))))

private lemma checkTree2D_largeRLLLRL_ok :
    checkTree2D 13 300000 547500 625000 750000 tree2D_largeRLLLRL = true := by
  decide +kernel

private def tree2D_largeRLLLRRL : Tree2D :=
  .splitTau 671250
    (.splitLam 656250 (.leaf 300000) (.splitTau 609375 (.leaf 300000) (.leaf 300000)))
    (.splitLam 656250 (.leaf 300000) (.splitTau 733125 (.leaf 300000) (.leaf 300000)))

private lemma checkTree2D_largeRLLLRRL_ok :
    checkTree2D 13 547500 795000 625000 687500 tree2D_largeRLLLRRL = true := by
  decide +kernel

private def tree2D_largeRLLLRRR : Tree2D :=
  .splitTau 671250
    (.splitLam 718750
       (.splitTau 609375 (.leaf 300000) (.leaf 300000))
       (.splitTau 609375 (.leaf 300000) (.leaf 300000)))
    (.splitLam 718750 (.splitTau 733125 (.leaf 300000) (.leaf 300000)) (.leaf 300000))

private lemma checkTree2D_largeRLLLRRR_ok :
    checkTree2D 13 547500 795000 687500 750000 tree2D_largeRLLLRRR = true := by
  decide +kernel

private def tree2D_largeRLLR : Tree2D :=
  .splitLam 625000
    (.splitTau 1042500
       (.splitLam 562500 (.splitTau 918750 (.leaf 350000) (.leaf 300000)) (.leaf 300000))
       (.leaf 300000))
    (.leaf 300000)

private lemma checkTree2D_largeRLLR_ok :
    checkTree2D 13 795000 1290000 500000 750000 tree2D_largeRLLR = true := by
  decide +kernel

private def tree2D_largeRLRLLLL : Tree2D :=
  .splitTau 423750
    (.splitLam 781250 (.leaf 300000) (.leaf 300000))
    (.splitLam 781250
       (.splitTau 485625 (.leaf 300000) (.leaf 300000))
       (.splitTau 485625 (.leaf 300000) (.leaf 250000)))

private lemma checkTree2D_largeRLRLLLL_ok :
    checkTree2D 13 300000 547500 750000 812500 tree2D_largeRLRLLLL = true := by
  decide +kernel

private def tree2D_largeRLRLLLR : Tree2D :=
  .splitTau 423750
    (.splitLam 843750 (.leaf 300000) (.splitTau 361875 (.leaf 300000) (.leaf 300000)))
    (.splitLam 843750
       (.splitTau 485625 (.leaf 300000) (.leaf 250000))
       (.splitTau 485625 (.leaf 300000) (.splitLam 859375 (.leaf 300000) (.leaf 300000))))

private lemma checkTree2D_largeRLRLLLR_ok :
    checkTree2D 13 300000 547500 812500 875000 tree2D_largeRLRLLLR = true := by
  decide +kernel

private def tree2D_largeRLRLLRL : Tree2D :=
  .splitTau 671250
    (.splitLam 781250
       (.splitTau 609375 (.splitLam 765625 (.leaf 300000) (.leaf 300000)) (.leaf 275000))
       (.splitTau 609375 (.splitLam 796875 (.leaf 300000) (.leaf 250000)) (.leaf 275000)))
    (.leaf 300000)

private lemma checkTree2D_largeRLRLLRL_ok :
    checkTree2D 13 547500 795000 750000 812500 tree2D_largeRLRLLRL = true := by
  decide +kernel

private def tree2D_largeRLRLLRR : Tree2D :=
  .splitTau 671250
    (.splitLam 843750
       (.splitTau 609375
          (.splitLam 828125 (.leaf 250000) (.leaf 250000))
          (.splitLam 828125 (.leaf 300000) (.leaf 300000)))
       (.splitTau 609375 (.splitLam 859375 (.leaf 250000) (.leaf 250000)) (.leaf 300000)))
    (.leaf 300000)

private lemma checkTree2D_largeRLRLLRR_ok :
    checkTree2D 13 547500 795000 812500 875000 tree2D_largeRLRLLRR = true := by
  decide +kernel

private def tree2D_largeRLRLRLL : Tree2D :=
  .splitTau 423750
    (.splitLam 906250
       (.splitTau 361875 (.leaf 300000) (.leaf 300000))
       (.splitTau 361875 (.leaf 300000) (.leaf 300000)))
    (.splitLam 906250
       (.splitTau 485625 (.leaf 300000) (.splitLam 890625 (.leaf 300000) (.leaf 300000)))
       (.splitTau 485625 (.leaf 300000) (.splitLam 921875 (.leaf 300000) (.leaf 300000))))

private lemma checkTree2D_largeRLRLRLL_ok :
    checkTree2D 13 300000 547500 875000 937500 tree2D_largeRLRLRLL = true := by
  decide +kernel

private def tree2D_largeRLRLRLR : Tree2D :=
  .splitTau 423750
    (.splitLam 968750 (.leaf 300000) (.leaf 300000))
    (.splitLam 968750
       (.splitTau 485625 (.leaf 300000) (.leaf 250000))
       (.splitTau 485625 (.leaf 300000) (.leaf 300000)))

private lemma checkTree2D_largeRLRLRLR_ok :
    checkTree2D 13 300000 547500 937500 1000000 tree2D_largeRLRLRLR = true := by
  decide +kernel

private def tree2D_largeRLRLRR : Tree2D :=
  .splitLam 937500
    (.splitTau 671250
       (.splitLam 906250
          (.splitTau 609375 (.splitLam 890625 (.leaf 250000) (.leaf 250000)) (.leaf 300000))
          (.splitTau 609375 (.splitLam 921875 (.leaf 300000) (.leaf 300000)) (.leaf 300000)))
       (.leaf 300000))
    (.splitTau 671250
       (.splitLam 968750
          (.splitTau 609375 (.leaf 250000) (.leaf 300000))
          (.splitTau 609375 (.leaf 300000) (.leaf 300000)))
       (.leaf 300000))

private lemma checkTree2D_largeRLRLRR_ok :
    checkTree2D 13 547500 795000 875000 1000000 tree2D_largeRLRLRR = true := by
  decide +kernel

private def tree2D_largeRLRR : Tree2D :=
  .leaf 300000

private lemma checkTree2D_largeRLRR_ok :
    checkTree2D 13 795000 1290000 750000 1000000 tree2D_largeRLRR = true := by
  decide +kernel

private def tree2D_largeRR : Tree2D :=
  .leaf 300000

private lemma checkTree2D_largeRR_ok :
    checkTree2D 13 1290000 2280000 500000 1000000 tree2D_largeRR = true := by
  decide +kernel

private def treeLargeN : Tree2D :=
  (.splitLam 500000
    (.splitTau 1290000
      (.splitLam 250000
        tree2D_largeLLL
        (.splitTau 795000
          tree2D_largeLLRL
          tree2D_largeLLRR))
      tree2D_largeLR)
    (.splitTau 1290000
      (.splitLam 750000
        (.splitTau 795000
          (.splitLam 625000
            tree2D_largeRLLLL
            (.splitTau 547500
              tree2D_largeRLLLRL
              (.splitLam 687500
                tree2D_largeRLLLRRL
                tree2D_largeRLLLRRR)))
          tree2D_largeRLLR)
        (.splitTau 795000
          (.splitLam 875000
            (.splitTau 547500
              (.splitLam 812500
                tree2D_largeRLRLLLL
                tree2D_largeRLRLLLR)
              (.splitLam 812500
                tree2D_largeRLRLLRL
                tree2D_largeRLRLLRR))
            (.splitTau 547500
              (.splitLam 937500
                tree2D_largeRLRLRLL
                tree2D_largeRLRLRLR)
              tree2D_largeRLRLRR))
          tree2D_largeRLRR))
      tree2D_largeRR))

private lemma checkTreeLargeN_ok :
    checkTree2D 13 300000 2280000 0 1000000 treeLargeN = true :=
  (checkTree2D_splitLam_true (by decide) (by decide)
    (checkTree2D_splitTau_true (by decide) (by decide)
      (checkTree2D_splitLam_true (by decide) (by decide)
        checkTree2D_largeLLL_ok
        (checkTree2D_splitTau_true (by decide) (by decide)
          checkTree2D_largeLLRL_ok
          checkTree2D_largeLLRR_ok))
      checkTree2D_largeLR_ok)
    (checkTree2D_splitTau_true (by decide) (by decide)
      (checkTree2D_splitLam_true (by decide) (by decide)
        (checkTree2D_splitTau_true (by decide) (by decide)
          (checkTree2D_splitLam_true (by decide) (by decide)
            checkTree2D_largeRLLLL_ok
            (checkTree2D_splitTau_true (by decide) (by decide)
              checkTree2D_largeRLLLRL_ok
              (checkTree2D_splitLam_true (by decide) (by decide)
                checkTree2D_largeRLLLRRL_ok
                checkTree2D_largeRLLLRRR_ok)))
          checkTree2D_largeRLLR_ok)
        (checkTree2D_splitTau_true (by decide) (by decide)
          (checkTree2D_splitLam_true (by decide) (by decide)
            (checkTree2D_splitTau_true (by decide) (by decide)
              (checkTree2D_splitLam_true (by decide) (by decide)
                checkTree2D_largeRLRLLLL_ok
                checkTree2D_largeRLRLLLR_ok)
              (checkTree2D_splitLam_true (by decide) (by decide)
                checkTree2D_largeRLRLLRL_ok
                checkTree2D_largeRLRLLRR_ok))
            (checkTree2D_splitTau_true (by decide) (by decide)
              (checkTree2D_splitLam_true (by decide) (by decide)
                checkTree2D_largeRLRLRLL_ok
                checkTree2D_largeRLRLRLR_ok)
              checkTree2D_largeRLRLRR_ok))
          checkTree2D_largeRLRR_ok))
      checkTree2D_largeRR_ok))

private lemma inv_beta3_ge_of_eps_lt {β3 : ℝ} {n lMin : ℕ}
    (hn : 1 ≤ n) (hβ3 : 1 ≤ β3)
    (hε : β3 / Real.sqrt (n : ℝ) < 114 / 100)
    (hl : (lMin : ℝ) ^ 2 * 114 ^ 2 * (n : ℝ) ≤ 100 ^ 2 * (fpScale : ℝ) ^ 2) :
    (lMin : ℝ) / fpScale ≤ 1 / β3 := by
  have hβ3_pos : 0 < β3 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hβ3_lt : β3 < (114 / 100 : ℝ) * Real.sqrt (n : ℝ) := (div_lt_iff₀ hsqn_pos).mp hε
  have h1 : (lMin : ℝ) * (114 / 100 : ℝ) * Real.sqrt (n : ℝ) ≤ (fpScale : ℝ) := by
    have hsq : ((lMin : ℝ) * (114 / 100 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 ≤ (fpScale : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      nlinarith
    exact le_of_sq_le_sq hsq fpScale_pos.le
  rw [div_le_div_iff₀ fpScale_pos hβ3_pos, one_mul]
  have hmul : (lMin : ℝ) * β3 ≤ (lMin : ℝ) * ((114 / 100 : ℝ) * Real.sqrt (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hβ3_lt.le (Nat.cast_nonneg lMin)
  linarith

/-- **Intermediate-regime Berry–Esseen theorem with Shevtsova's `0.4748` constant**: for every
sample size `1 ≤ n` and standardized probability measures `μ, ν` with `charFun ν t =
(charFun μ (t / √n)) ^ n`, whenever `β₃ / √n < 114 / 100` and `(β₃ + 1) / √n > 3 / 10`,
every threshold `x : ℝ` satisfies
`|cdf ν x - cdf (gaussianReal 0 1) x| ≤ (4748 / 10000) * (β₃ / √n)`. -/
theorem abs_cdf_sub_cdf_gaussianReal_le_shevtsova_of_eps_lt_of_tau_gt
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 1 ≤ n)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (hν_int : Integrable (fun y : ℝ ↦ |y|) ν)
    (hcf : ∀ t : ℝ, charFun ν t = (charFun μ (t / Real.sqrt (n : ℝ))) ^ n)
    (hε : (∫ x : ℝ, |x| ^ 3 ∂μ) / Real.sqrt (n : ℝ) < 114 / 100)
    (hτ : (3 / 10 : ℝ) < ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ))
    (x : ℝ) :
    |cdf ν x - cdf (gaussianReal 0 1) x| ≤
      (4748 / 10000 : ℝ) * ((∫ y : ℝ, |y| ^ 3 ∂μ) / Real.sqrt (n : ℝ)) := by
  set β3 := ∫ y : ℝ, |y| ^ 3 ∂μ
  have hβ3 : 1 ≤ β3 := one_le_integral_abs_cube hint hvar
  have hβ3_pos : 0 < β3 := by linarith
  have hlam_le1 : 1 / β3 ≤ (1000000 : ℝ) / fpScale := by
    have hfp : (1000000 : ℝ) / fpScale = 1 := by rw [fpScale_eq]; norm_num
    rw [hfp]; exact div_le_one_of_le₀ hβ3 hβ3_pos.le
  by_cases hn13 : 13 ≤ n
  · have htau_lo : (300000 : ℝ) / fpScale ≤ (β3 + 1) / Real.sqrt (n : ℝ) := by
      have : (300000 : ℝ) / fpScale = 3 / 10 := by rw [fpScale_eq]; norm_num
      linarith
    have htau_hi : (β3 + 1) / Real.sqrt (n : ℝ) ≤ (2280000 : ℝ) / fpScale := by
      have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      have hle2 : (β3 + 1) / Real.sqrt (n : ℝ) ≤ 2 * (β3 / Real.sqrt (n : ℝ)) := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hsqn_pos]; linarith
      have : (2280000 : ℝ) / fpScale = 228 / 100 := by rw [fpScale_eq]; norm_num
      linarith
    have hlam_lo : ((0 : ℕ) : ℝ) / fpScale ≤ 1 / β3 := by
      simp only [Nat.cast_zero, zero_div]; positivity
    exact abs_cdf_sub_cdf_gaussianReal_le_of_checkTree2D (by decide) hn13 hint hmean hvar hν_int
      hcf hε ⟨htau_lo, htau_hi⟩ ⟨hlam_lo, hlam_le1⟩ checkTreeLargeN_ok x
  · have hn_le12 : n ≤ 12 := by omega
    interval_cases n
    · exact abs_cdf_sub_cdf_gaussianReal_le_of_checkTree1D hn hint hmean hvar hν_int hcf
        ⟨inv_beta3_ge_of_eps_lt hn hβ3 hε (by rw [fpScale_eq]; norm_num), hlam_le1⟩
        checkTreeFixed1_ok x
    · exact abs_cdf_sub_cdf_gaussianReal_le_of_checkTree1D hn hint hmean hvar hν_int hcf
        ⟨inv_beta3_ge_of_eps_lt hn hβ3 hε (by rw [fpScale_eq]; norm_num), hlam_le1⟩
        checkTreeFixed2_ok x
    · exact abs_cdf_sub_cdf_gaussianReal_le_of_checkTree1D hn hint hmean hvar hν_int hcf
        ⟨inv_beta3_ge_of_eps_lt hn hβ3 hε (by rw [fpScale_eq]; norm_num), hlam_le1⟩
        checkTreeFixed3_ok x
    · exact abs_cdf_sub_cdf_gaussianReal_le_of_checkTree1D hn hint hmean hvar hν_int hcf
        ⟨inv_beta3_ge_of_eps_lt hn hβ3 hε (by rw [fpScale_eq]; norm_num), hlam_le1⟩
        checkTreeFixed4_ok x
    · exact abs_cdf_sub_cdf_gaussianReal_le_of_checkTree1D hn hint hmean hvar hν_int hcf
        ⟨inv_beta3_ge_of_eps_lt hn hβ3 hε (by rw [fpScale_eq]; norm_num), hlam_le1⟩
        checkTreeFixed5_ok x
    · exact abs_cdf_sub_cdf_gaussianReal_le_of_checkTree1D hn hint hmean hvar hν_int hcf
        ⟨inv_beta3_ge_of_eps_lt hn hβ3 hε (by rw [fpScale_eq]; norm_num), hlam_le1⟩
        checkTreeFixed6_ok x
    · exact abs_cdf_sub_cdf_gaussianReal_le_of_checkTree1D hn hint hmean hvar hν_int hcf
        ⟨inv_beta3_ge_of_eps_lt hn hβ3 hε (by rw [fpScale_eq]; norm_num), hlam_le1⟩
        checkTreeFixed7_ok x
    · exact abs_cdf_sub_cdf_gaussianReal_le_of_checkTree1D hn hint hmean hvar hν_int hcf
        ⟨inv_beta3_ge_of_eps_lt hn hβ3 hε (by rw [fpScale_eq]; norm_num), hlam_le1⟩
        checkTreeFixed8_ok x
    · exact abs_cdf_sub_cdf_gaussianReal_le_of_checkTree1D hn hint hmean hvar hν_int hcf
        ⟨inv_beta3_ge_of_eps_lt hn hβ3 hε (by rw [fpScale_eq]; norm_num), hlam_le1⟩
        checkTreeFixed9_ok x
    · exact abs_cdf_sub_cdf_gaussianReal_le_of_checkTree1D hn hint hmean hvar hν_int hcf
        ⟨inv_beta3_ge_of_eps_lt hn hβ3 hε (by rw [fpScale_eq]; norm_num), hlam_le1⟩
        checkTreeFixed10_ok x
    · exact abs_cdf_sub_cdf_gaussianReal_le_of_checkTree1D hn hint hmean hvar hν_int hcf
        ⟨inv_beta3_ge_of_eps_lt hn hβ3 hε (by rw [fpScale_eq]; norm_num), hlam_le1⟩
        checkTreeFixed11_ok x
    · exact abs_cdf_sub_cdf_gaussianReal_le_of_checkTree1D hn hint hmean hvar hν_int hcf
        ⟨inv_beta3_ge_of_eps_lt hn hβ3 hε (by rw [fpScale_eq]; norm_num), hlam_le1⟩
        checkTreeFixed12_ok x

end PaperLib.Probability.CentralLimitTheorem.BerryEsseen
