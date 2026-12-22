/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HardyZCert
import PaperLib.NumberTheory.RiemannZeta.TuringGrid

/-!
# Certified Numerical Grid for RH Verification up to `T = 671`

This module isolates the kernel-decided Hardy `Z` sign certificates at 394 alternating points on
`[14, 671]` together with the 72 Backlund top-line midpoint evaluations on `[1/2, 2] + 671 i`,
using the certified pure-`Nat` evaluators and generic grid verifiers from
`PaperLib.NumberTheory.RiemannZeta.TuringGrid` and exporting only their verified soundness
properties with `turingPts` kept abstract downstream.
-/

open Complex
open PaperLib.NumberTheory.RiemannZeta

namespace PaperLib.NumberTheory.ExplicitPrimeAbundancy

/-! ### 1. Certified Hardy `Z` Sign Chunks on `[14, 671]` -/


private def turingChunk_0 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (14, 1, 8, -1784437239, false), (18, 1, 8, 79753142, true), (23, 1, 8, 3029898138, false),
  (28, 1, 8, 6527885131, true), (32, 1, 8, 9653042301, false), (35, 1, 9, 12163043332, true),
  (39, 1, 10, 15708150223, false), (42, 1, 11, 18502944508, true),
  (46, 1, 12, 22394880510, false), (49, 1, 13, 25428910095, true),
  (52, 1, 13, 28554833875, false), (55, 1, 14, 31767344186, true),
  (58, 1, 15, 35061713298, false), (60, 1, 15, 37301325793, true),
  (63, 1, 16, 40722917208, false), (66, 1, 17, 44215964214, true),
  (68, 1, 17, 46582742636, false), (71, 1, 18, 50187800696, true),
  (74, 1, 19, 53856257910, false), (76, 1, 19, 56335839326, true),
  (78, 1, 20, 58841739569, false), (81, 1, 21, 62648470493, true),
  (84, 1, 21, 66510769681, false), (86, 1, 22, 69115520802, true),
  (88, 1, 22, 71743529833, false), (91, 1, 23, 75728001943, true),
  (93, 1, 24, 78411893762, false), (95, 1, 24, 81117292615, true),
  (98, 1, 25, 85214731119, false), (100, 1, 25, 87971956897, true),
  (102, 1, 26, 90749184009, false), (105, 1, 27, 94951673315, true),
  (106, 1, 27, 96362088387, false), (109, 1, 28, 100621460380, true),
  (223, 2, 28, 104202525409, false), (113, 1, 29, 106364658423, true),
  (115, 1, 29, 109262966981, false), (118, 1, 30, 113642946844, true),
  (120, 1, 30, 116584181501, false), (122, 1, 31, 119542083596, true),
  (124, 1, 31, 122516379868, false), (126, 1, 32, 125506805872, true),
  (128, 1, 32, 128513105559, false), (130, 1, 33, 131535030881, true),
  (132, 1, 33, 134572341426, false), (134, 1, 34, 137624804066, true),
  (136, 1, 34, 140692192633, false), (139, 1, 35, 145320783155, true),
  (140, 1, 35, 146870875852, false), (142, 1, 36, 149981750293, true),
  (145, 1, 37, 154674409929, false), (147, 1, 37, 157820131665, true),
  (149, 1, 38, 160979459264, false), (301, 2, 38, 163357773756, true),
  (152, 1, 38, 165743563456, false)
]

private lemma check_turingChunk_0 : sCheckHardyZList turingChunk_0 = true := by rfl

private def turingChunk_1 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (155, 1, 39, 170537274833, true), (157, 1, 40, 173749246925, false),
  (158, 1, 40, 175360020281, true), (160, 1, 40, 178591040824, false),
  (162, 1, 41, 181834561693, true), (164, 1, 41, 185090428554, false),
  (166, 1, 42, 188358490840, true), (168, 1, 42, 191638601610, false),
  (339, 2, 43, 194106505088, true), (172, 1, 43, 198234398213, false),
  (174, 1, 44, 201549807172, true), (176, 1, 44, 204876710638, false),
  (177, 1, 45, 206544431874, true), (179, 1, 45, 209888333097, false),
  (181, 1, 46, 213243407738, true), (183, 1, 46, 216609532327, false),
  (185, 1, 47, 219986586095, true), (187, 1, 47, 223374450885, false),
  (188, 1, 47, 225072401182, true), (191, 1, 48, 230182153455, false),
  (193, 1, 49, 233601767239, true), (194, 1, 49, 235315466906, false),
  (196, 1, 49, 238750585015, true), (198, 1, 50, 242195907383, false),
  (200, 1, 50, 245651330932, true), (202, 1, 51, 249116754648, false),
  (203, 1, 51, 250853185550, true), (205, 1, 52, 254333424473, false)
]

private lemma check_turingChunk_1 : sCheckHardyZList turingChunk_1 = true := by rfl

private def turingChunk_2 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (207, 1, 52, 257823419648, true), (209, 1, 53, 261323076809, false),
  (211, 1, 53, 264832303494, true), (212, 1, 53, 266590476994, false),
  (214, 1, 54, 270113888420, true), (215, 1, 54, 271879104303, false),
  (218, 1, 55, 277188662524, true), (220, 1, 55, 280739853712, false),
  (221, 1, 56, 282518863598, true), (223, 1, 56, 286083660531, false),
  (449, 2, 57, 288763148345, true), (226, 1, 57, 291447647332, false),
  (228, 1, 57, 295034717048, true), (230, 1, 58, 298630558807, false),
  (463, 2, 58, 301333150842, true), (233, 1, 59, 304040602522, false),
  (235, 1, 59, 307658043527, true), (237, 1, 60, 311283995273, false),
  (239, 1, 60, 314918385938, true), (240, 1, 60, 316738723750, false),
  (242, 1, 61, 320385640748, true), (244, 1, 61, 324040822302, false)
]

private lemma check_turingChunk_2 : sCheckHardyZList turingChunk_2 = true := by rfl

private def turingChunk_3 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (246, 1, 62, 327704200670, true), (248, 1, 62, 331375709208, false),
  (249, 1, 63, 333214491760, true), (250, 1, 63, 335055282350, false),
  (252, 1, 63, 338742855577, true), (254, 1, 64, 342438365396, false),
  (256, 1, 64, 346141749311, true), (257, 1, 65, 347996374794, false),
  (259, 1, 65, 351711454808, true), (260, 1, 65, 353571894317, false),
  (262, 1, 66, 357298535211, true), (264, 1, 66, 361032809768, false),
  (266, 1, 67, 364774660154, true), (267, 1, 67, 366648408449, false),
  (269, 1, 68, 370401516043, true), (271, 1, 68, 374162058649, false),
  (272, 1, 68, 376045100903, true), (274, 1, 69, 379816693395, false),
  (276, 1, 69, 383595585223, true)
]

private lemma check_turingChunk_3 : sCheckHardyZList turingChunk_3 = true := by rfl

private def turingChunk_4 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (277, 1, 70, 385487751828, false), (279, 1, 70, 389277493718, true),
  (281, 1, 71, 393074404129, false), (283, 1, 71, 396878432038, true),
  (284, 1, 71, 398783099307, false), (286, 1, 72, 402597709369, true),
  (287, 1, 72, 404507639850, false), (289, 1, 73, 408332721254, true),
  (291, 1, 73, 412164723129, false), (293, 1, 74, 416003597910, true),
  (294, 1, 74, 417925597955, false), (295, 1, 74, 419849298683, true),
  (297, 1, 75, 423701779169, false), (299, 1, 75, 427560993712, true),
  (301, 1, 76, 431426897268, false), (302, 1, 76, 433362343514, true),
  (304, 1, 76, 437238197438, false)
]

private lemma check_turingChunk_4 : sCheckHardyZList turingChunk_4 = true := by rfl

private def turingChunk_5 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (305, 1, 77, 439178594224, true), (307, 1, 77, 443064300479, false),
  (309, 1, 78, 446956521439, true), (311, 1, 78, 450855214936, false),
  (312, 1, 78, 452806975857, true), (313, 1, 79, 454760339345, false),
  (315, 1, 79, 458671853574, true), (317, 1, 80, 462589717052, false),
  (318, 1, 80, 464551017221, true), (320, 1, 80, 468478329620, false),
  (322, 1, 81, 472411892059, true), (323, 1, 81, 474381004894, false),
  (324, 1, 81, 476351665718, true), (326, 1, 82, 480297612256, false),
  (328, 1, 82, 484249693802, true), (659, 2, 83, 487217758539, false)
]

private lemma check_turingChunk_5 : sCheckHardyZList turingChunk_5 = true := by rfl

private def turingChunk_6 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (331, 1, 83, 490189237552, true), (333, 1, 84, 494156493943, false),
  (334, 1, 84, 496142376655, true), (336, 1, 84, 500118628635, false),
  (337, 1, 85, 502108988993, true), (339, 1, 85, 506094156363, false),
  (340, 1, 85, 508088954622, true), (342, 1, 86, 512082958600, false),
  (344, 1, 86, 516082810564, true), (345, 1, 87, 518084918901, false),
  (347, 1, 87, 522093479217, true), (348, 1, 87, 524099922844, false),
  (350, 1, 88, 528117116331, true), (351, 1, 88, 530127857982, false),
  (353, 1, 89, 534153610746, true)
]

private lemma check_turingChunk_6 : sCheckHardyZList turingChunk_6 = true := by rfl

private def turingChunk_7 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (355, 1, 89, 538185029263, false), (357, 1, 90, 542222081612, true),
  (715, 2, 90, 543232221279, false), (359, 1, 90, 546264736231, true),
  (361, 1, 91, 550312961910, false), (362, 1, 91, 552339154239, true),
  (364, 1, 91, 556395678742, false), (365, 1, 92, 558426003327, true),
  (367, 1, 92, 562490758350, false), (368, 1, 114, 564525181322, true),
  (370, 1, 93, 568598099676, false), (372, 1, 93, 572676423461, true),
  (747, 2, 94, 575738696120, false)
]

private lemma check_turingChunk_7 : sCheckHardyZList turingChunk_7 = true := by rfl

private def turingChunk_8 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (375, 1, 94, 578803980836, true), (376, 1, 94, 580849171391, false),
  (378, 1, 95, 584943538339, true), (379, 1, 95, 586992707697, false),
  (381, 1, 96, 591095000729, true), (382, 1, 96, 593148117478, false),
  (384, 1, 96, 597258274265, true), (385, 1, 97, 599315307485, false),
  (387, 1, 97, 603433266669, true), (388, 1, 97, 605494185922, false),
  (390, 1, 98, 609619887098, true), (392, 1, 98, 613750716501, false),
  (393, 1, 99, 615818046101, true)
]

private lemma check_turingChunk_8 : sCheckHardyZList turingChunk_8 = true := by rfl

private def turingChunk_9 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (395, 1, 99, 619956518870, false), (396, 1, 99, 622027655598, true),
  (397, 1, 100, 624100054952, false), (399, 1, 100, 628248628839, true),
  (401, 1, 101, 632402215278, false), (402, 1, 101, 634480880382, true),
  (404, 1, 101, 638641938852, false), (405, 1, 102, 640724326059, true),
  (407, 1, 102, 644892801142, false), (408, 1, 102, 646978882949, true),
  (410, 1, 103, 651154720043, false), (411, 1, 103, 653244469350, true)
]

private lemma check_turingChunk_9 : sCheckHardyZList turingChunk_9 = true := by rfl

private def turingChunk_10 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (413, 1, 104, 657427614651, false), (414, 1, 104, 659521004753, true),
  (1661, 4, 104, 662139440411, false), (417, 1, 105, 665808409817, true),
  (419, 1, 105, 670006013229, false), (420, 1, 105, 672106606341, true),
  (421, 1, 106, 674208389929, false), (423, 1, 106, 678415517241, true),
  (424, 1, 106, 680520855349, false), (426, 1, 107, 684735066528, true),
  (428, 1, 107, 688953972561, false), (429, 1, 108, 691065179284, true)
]

private lemma check_turingChunk_10 : sCheckHardyZList turingChunk_10 = true := by rfl

private def turingChunk_11 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (431, 1, 108, 695291086524, false), (432, 1, 108, 697405781635, true),
  (433, 1, 109, 699521634153, false), (435, 1, 109, 703756800736, true),
  (437, 1, 110, 707996565036, false), (438, 1, 110, 710118164747, true),
  (439, 1, 110, 712240906011, false), (441, 1, 111, 716489802811, true),
  (442, 1, 111, 718615953181, false), (444, 1, 111, 722871645035, true),
  (445, 1, 112, 725001181424, false)
]

private lemma check_turingChunk_11 : sCheckHardyZList turingChunk_11 = true := by rfl

private def turingChunk_12 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (447, 1, 112, 729263622472, true), (448, 1, 112, 731396522104, false),
  (450, 1, 113, 735665667098, true), (451, 1, 113, 737801907501, false),
  (453, 1, 114, 742077711798, true), (454, 1, 114, 744217270799, false),
  (456, 1, 114, 748499690346, true), (457, 1, 115, 750642546063, false),
  (459, 1, 115, 754931537386, true), (460, 1, 115, 757077668225, false),
  (461, 1, 116, 759224886022, true)
]

private lemma check_turingChunk_12 : sCheckHardyZList turingChunk_12 = true := by rfl

private def turingChunk_13 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (463, 1, 116, 763522573066, false), (465, 1, 117, 767824579777, true),
  (466, 1, 117, 769977197196, false), (467, 1, 117, 772130887577, true),
  (469, 1, 118, 776441478046, false), (470, 1, 118, 778598373568, true),
  (472, 1, 118, 782915353844, false), (473, 1, 119, 785075434091, true),
  (475, 1, 119, 789398763604, false), (476, 1, 119, 791562008420, true),
  (477, 1, 120, 793726303657, false)
]

private lemma check_turingChunk_13 : sCheckHardyZList turingChunk_13 = true := by rfl

private def turingChunk_14 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (957, 2, 120, 796974711236, true), (480, 1, 120, 800225469917, false),
  (482, 1, 121, 804563459400, true), (483, 1, 121, 806734011238, false),
  (485, 1, 122, 811078218366, true), (486, 1, 122, 813251869389, false),
  (487, 1, 122, 815426549218, true), (489, 1, 123, 819778986858, false),
  (491, 1, 123, 824135514488, true), (492, 1, 123, 826315306839, false)
]

private lemma check_turingChunk_14 : sCheckHardyZList turingChunk_14 = true := by rfl

private def turingChunk_15 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (987, 2, 124, 829586900209, true), (495, 1, 124, 832860773218, false),
  (496, 1, 124, 835044618277, true), (498, 1, 125, 839415330562, false),
  (499, 1, 125, 841602193739, true), (501, 1, 126, 845978924105, false),
  (502, 1, 126, 848168787292, true), (503, 1, 126, 850359646496, false),
  (505, 1, 127, 854744345042, true), (506, 1, 127, 856938180446, false)
]

private lemma check_turingChunk_15 : sCheckHardyZList turingChunk_15 = true := by rfl

private def turingChunk_16 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (508, 1, 127, 861328813735, true), (509, 1, 128, 863525607729, false),
  (511, 1, 128, 867922140748, true), (512, 1, 128, 870121875928, false),
  (513, 1, 129, 872322587671, true), (515, 1, 129, 876726933239, false),
  (516, 1, 129, 878930563279, true), (518, 1, 130, 883340728463, false),
  (519, 1, 130, 885547259867, true), (521, 1, 131, 889963210995, false)
]

private lemma check_turingChunk_16 : sCheckHardyZList turingChunk_16 = true := by rfl

private def turingChunk_17 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (522, 1, 131, 892172627023, true), (523, 1, 131, 894383000905, false),
  (525, 1, 132, 898806614916, true), (526, 1, 132, 901019851403, false),
  (528, 1, 132, 905449174285, true), (529, 1, 133, 907665257080, false),
  (530, 1, 133, 909882285055, true), (532, 1, 133, 914319169418, false),
  (533, 1, 134, 916539022260, true)
]

private lemma check_turingChunk_17 : sCheckHardyZList turingChunk_17 = true := by rfl

private def turingChunk_18 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (535, 1, 134, 920981540448, false), (536, 1, 134, 923204202288, true),
  (538, 1, 135, 927652322738, false), (539, 1, 135, 929877777881, true),
  (1081, 2, 136, 933217699392, false), (541, 1, 136, 934331469383, true),
  (543, 1, 136, 938788857750, false), (545, 1, 137, 943249929367, true),
  (546, 1, 137, 945481842167, false)
]

private lemma check_turingChunk_18 : sCheckHardyZList turingChunk_18 = true := by rfl

private def turingChunk_19 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (1095, 2, 137, 948831427877, true), (549, 1, 138, 952183068383, false),
  (550, 1, 138, 954418634168, true), (552, 1, 138, 958892491362, false),
  (553, 1, 139, 961130779477, true), (555, 1, 139, 965610066554, false),
  (556, 1, 139, 967851062258, true), (557, 1, 140, 970092957243, false),
  (559, 1, 140, 974579438604, true)
]

private lemma check_turingChunk_19 : sCheckHardyZList turingChunk_19 = true := by rfl

private def turingChunk_20 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (560, 1, 140, 976824021768, false), (561, 1, 141, 979069497790, true),
  (563, 1, 141, 983563122045, false), (2257, 4, 142, 986373441961, true),
  (566, 1, 142, 990310215256, false), (567, 1, 142, 992561015198, true),
  (568, 1, 142, 994812696975, false), (570, 1, 143, 999318699828, true),
  (571, 1, 143, 1001573017815, false)
]

private lemma check_turingChunk_20 : sCheckHardyZList turingChunk_20 = true := by rfl

private def turingChunk_21 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (573, 1, 144, 1006084279231, true), (574, 1, 144, 1008341219603, false),
  (1151, 2, 144, 1011728262963, true), (577, 1, 145, 1015117261147, false),
  (578, 1, 145, 1017377676772, true), (580, 1, 145, 1021901101686, false),
  (581, 1, 146, 1024164107992, true), (583, 1, 146, 1028692700881, false)
]

private lemma check_turingChunk_21 : sCheckHardyZList turingChunk_21 = true := by rfl

private def turingChunk_22 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (584, 1, 146, 1030958284513, true), (585, 1, 147, 1033224724309, false),
  (586, 1, 156, 1035492018806, true), (588, 1, 147, 1040029166076, false),
  (589, 1, 148, 1042299015946, true), (591, 1, 148, 1046841260938, false),
  (592, 1, 148, 1049113653187, true), (593, 1, 149, 1051386890031, false)
]

private lemma check_turingChunk_22 : sCheckHardyZList turingChunk_22 = true := by rfl

private def turingChunk_23 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (595, 1, 149, 1055935891811, true), (596, 1, 149, 1058211653914, false),
  (598, 1, 150, 1062765693493, true), (599, 1, 150, 1065043968164, false),
  (600, 1, 150, 1067323077560, true), (602, 1, 151, 1071883794967, false),
  (603, 1, 151, 1074165400209, true), (604, 1, 151, 1076447834639, false)
]

private lemma check_turingChunk_23 : sCheckHardyZList turingChunk_23 = true := by rfl

private def turingChunk_24 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (606, 1, 152, 1081015185575, true), (607, 1, 152, 1083300099350, false),
  (609, 1, 153, 1087872396714, true), (610, 1, 153, 1090159777599, false),
  (611, 1, 153, 1092447978157, true), (613, 1, 154, 1097026832928, false),
  (614, 1, 154, 1099317484472, true), (615, 1, 154, 1101608950348, false)
]

private lemma check_turingChunk_24 : sCheckHardyZList turingChunk_24 = true := by rfl

private def turingChunk_25 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (617, 1, 155, 1106194319806, true), (619, 1, 155, 1110782930760, false),
  (620, 1, 155, 1113078448524, true), (621, 1, 156, 1115374772739, false),
  (622, 1, 156, 1117671902107, true), (623, 1, 156, 1119969835334, false),
  (625, 1, 157, 1124568108208, true), (627, 1, 157, 1129169581087, false)
]

private lemma check_turingChunk_25 : sCheckHardyZList turingChunk_25 = true := by rfl

private def turingChunk_26 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (628, 1, 157, 1131471514337, true), (629, 1, 158, 1133774243765, false),
  (2523, 4, 158, 1137805932264, true), (632, 1, 158, 1140687196483, false),
  (633, 1, 159, 1142993098008, true), (635, 1, 159, 1147607269482, false),
  (636, 1, 159, 1149915536942, true), (1275, 2, 160, 1153379411804, false)
]

private lemma check_turingChunk_26 : sCheckHardyZList turingChunk_26 = true := by rfl

private def turingChunk_27 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (638, 1, 160, 1154534429121, true), (640, 1, 160, 1159156456101, false),
  (641, 1, 161, 1161468642077, true), (643, 1, 161, 1166095352910, false),
  (644, 1, 161, 1168409875340, true), (646, 1, 162, 1173041248190, false),
  (647, 1, 162, 1175358096206, true), (648, 1, 162, 1177675717020, false)
]

private lemma check_turingChunk_27 : sCheckHardyZList turingChunk_27 = true := by rfl

private def turingChunk_28 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (649, 1, 163, 1179994109439, true), (1301, 2, 163, 1183473142228, false),
  (652, 1, 163, 1186953904457, true), (654, 1, 164, 1191597604129, false),
  (655, 1, 164, 1193920601340, true), (656, 1, 164, 1196244361910, false),
  (658, 1, 165, 1200894168476, true)
]

private lemma check_turingChunk_28 : sCheckHardyZList turingChunk_28 = true := by rfl

private def turingChunk_29 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (659, 1, 165, 1203220212155, false), (660, 1, 165, 1205547014560, true),
  (662, 1, 166, 1210202890952, false), (663, 1, 166, 1212531962650, true),
  (665, 1, 167, 1217192367355, false), (666, 1, 167, 1219523698094, true),
  (667, 1, 167, 1221855779584, false)
]

private lemma check_turingChunk_29 : sCheckHardyZList turingChunk_29 = true := by rfl

private def turingChunk_30 : List (ℕ × ℕ × ℕ × ℤ × Bool) := [
  (668, 1, 167, 1224188610699, true), (670, 1, 168, 1228856517320, false),
  (671, 1, 168, 1231191590592, true)
]

private lemma check_turingChunk_30 : sCheckHardyZList turingChunk_30 = true := by rfl

public section

/-- The 394 certified grid points `(a, b, N, θS, pos)` on `[14, 671]`. -/
def turingPts : List (ℕ × ℕ × ℕ × ℤ × Bool) :=
  turingChunk_0 ++ ( turingChunk_1 ++ ( turingChunk_2 ++ ( turingChunk_3 ++ ( turingChunk_4 ++ (
  turingChunk_5 ++ ( turingChunk_6 ++ ( turingChunk_7 ++ ( turingChunk_8 ++ ( turingChunk_9 ++ (
  turingChunk_10 ++ ( turingChunk_11 ++ ( turingChunk_12 ++ ( turingChunk_13 ++ (
  turingChunk_14 ++ ( turingChunk_15 ++ ( turingChunk_16 ++ ( turingChunk_17 ++ (
  turingChunk_18 ++ ( turingChunk_19 ++ ( turingChunk_20 ++ ( turingChunk_21 ++ (
  turingChunk_22 ++ ( turingChunk_23 ++ ( turingChunk_24 ++ ( turingChunk_25 ++ (
  turingChunk_26 ++ ( turingChunk_27 ++ ( turingChunk_28 ++ ( turingChunk_29 ++ (
  turingChunk_30))))))))))))))))))))))))))))))

end

/-! ### 2. Grid Monotonicity, Sign Alternation, and Reciprocal-Sum Certificate -/

private def gridQ0 : List (ℕ × ℕ × ℕ × ℤ × Bool) :=
  turingChunk_0 ++ turingChunk_1 ++ turingChunk_2 ++ turingChunk_3

private def gridQ1 : List (ℕ × ℕ × ℕ × ℤ × Bool) :=
  turingChunk_4 ++ turingChunk_5 ++ turingChunk_6 ++ turingChunk_7 ++
  turingChunk_8 ++ turingChunk_9 ++ turingChunk_10

private def gridQ2 : List (ℕ × ℕ × ℕ × ℤ × Bool) :=
  turingChunk_11 ++ turingChunk_12 ++ turingChunk_13 ++ turingChunk_14 ++
  turingChunk_15 ++ turingChunk_16 ++ turingChunk_17 ++ turingChunk_18 ++
  turingChunk_19 ++ turingChunk_20

private def gridQ3 : List (ℕ × ℕ × ℕ × ℤ × Bool) :=
  turingChunk_21 ++ turingChunk_22 ++ turingChunk_23 ++ turingChunk_24 ++
  turingChunk_25 ++ turingChunk_26 ++ turingChunk_27 ++ turingChunk_28 ++
  turingChunk_29 ++ turingChunk_30

private lemma turingPts_eq_quarters :
    turingPts = gridQ0 ++ (gridQ1 ++ (gridQ2 ++ gridQ3)) := by
  simp only [turingPts, gridQ0, gridQ1, gridQ2, gridQ3, List.append_assoc]

private lemma checkGrid_q0 :
    checkGridChunk gridQ0 (277, 1, 70, 385487751828, false) = true := by rfl

private lemma checkGrid_q1 :
    checkGridChunk gridQ1 (431, 1, 108, 695291086524, false) = true := by rfl

private lemma checkGrid_q2 :
    checkGridChunk gridQ2 (573, 1, 144, 1006084279231, true) = true := by rfl

private lemma checkGrid_q3 : checkGridStep 671 1 gridQ3 = true := by rfl

private lemma checkGridStep_turingPts : checkGridStep 671 1 turingPts = true := by
  rw [turingPts_eq_quarters]
  have hne0 : gridQ0 ≠ [] := by simp [gridQ0, turingChunk_0]
  have hne1 : gridQ1 ≠ [] := by simp [gridQ1, turingChunk_4]
  have hne2 : gridQ2 ≠ [] := by simp [gridQ2, turingChunk_11]
  obtain ⟨t1, ht1⟩ : ∃ t, gridQ1 ++ (gridQ2 ++ gridQ3) =
      (277, 1, 70, 385487751828, false) :: t := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t, gridQ2 ++ gridQ3 = (431, 1, 108, 695291086524, false) :: t := ⟨_, rfl⟩
  obtain ⟨t3, ht3⟩ : ∃ t, gridQ3 = (573, 1, 144, 1006084279231, true) :: t := ⟨_, rfl⟩
  rw [ht1, checkGridStep_append 671 1 gridQ0 _ _ hne0, checkGrid_q0, Bool.true_and, ← ht1]
  rw [ht2, checkGridStep_append 671 1 gridQ1 _ _ hne1, checkGrid_q1, Bool.true_and, ← ht2]
  rw [ht3, checkGridStep_append 671 1 gridQ2 _ _ hne2, checkGrid_q2, Bool.true_and, ← ht3]
  exact checkGrid_q3

private lemma sumInvQ0 : sumInvAll gridQ0 = 2307352985 := by rfl

private lemma sumInvQ1 : sumInvAll gridQ1 = 561486739 := by rfl

private lemma sumInvQ2 : sumInvAll gridQ2 = 397397018 := by rfl

private lemma sumInvQ3 : sumInvDropLast gridQ3 = 232182787 := by rfl

private lemma sumInvDropLast_turingPts_le : sumInvDropLast turingPts ≤ 3500000000 := by
  rw [turingPts_eq_quarters]
  obtain ⟨t1, ht1⟩ : ∃ t, gridQ1 ++ (gridQ2 ++ gridQ3) =
      (277, 1, 70, 385487751828, false) :: t := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t, gridQ2 ++ gridQ3 = (431, 1, 108, 695291086524, false) :: t := ⟨_, rfl⟩
  obtain ⟨t3, ht3⟩ : ∃ t, gridQ3 = (573, 1, 144, 1006084279231, true) :: t := ⟨_, rfl⟩
  rw [ht1, sumInvDropLast_append, ← ht1]
  rw [ht2, sumInvDropLast_append, ← ht2]
  rw [ht3, sumInvDropLast_append, ← ht3]
  rw [sumInvQ0, sumInvQ1, sumInvQ2, sumInvQ3]; omega

/-! ### 3. Certified Backlund Top Line `Im s = 671` -/

private lemma check_top_left_0 : sCheckTopLineRange 80 160 10 160 1625000000 = true := by rfl

private lemma check_top_left_1 : sCheckTopLineRange 100 160 10 160 1625000000 = true := by rfl

private lemma check_top_left_2 : sCheckTopLineRange 120 160 10 160 1625000000 = true := by rfl

private lemma check_top_left_3 : sCheckTopLineRange 140 160 10 160 1625000000 = true := by rfl

private lemma check_top_right_0 : sCheckTopLineRange 64 64 8 160 1000000000 = true := by rfl

private lemma check_top_right_1 : sCheckTopLineRange 80 64 8 160 1000000000 = true := by rfl

private lemma check_top_right_2 : sCheckTopLineRange 96 64 8 160 1000000000 = true := by rfl

private lemma check_top_right_3 : sCheckTopLineRange 112 64 8 160 1000000000 = true := by rfl

public section

/-- The certified grid `turingPts` has exactly `394` points. -/
@[simp] theorem turingPts_length : turingPts.length = 394 := by
  have h0 : gridQ0.length = 124 := by rfl
  have h1 : gridQ1.length = 98 := by rfl
  have h2 : gridQ2.length = 99 := by rfl
  have h3 : gridQ3.length = 73 := by rfl
  rw [turingPts_eq_quarters, List.length_append, List.length_append, List.length_append,
    h0, h1, h2, h3]

/-- Every point in `turingPts` passes the certified Hardy `Z` sign check. -/
theorem turingPts_signs :
    ∀ p ∈ turingPts,
      if p.2.2.2.2 then 0 < hardyZ ((p.1 : ℝ) / (p.2.1 : ℝ))
      else hardyZ ((p.1 : ℝ) / (p.2.1 : ℝ)) < 0 := by
  refine sCheckHardyZList_sound ?_
  simp only [turingPts, sCheckHardyZList_append,
    check_turingChunk_0, check_turingChunk_1, check_turingChunk_2, check_turingChunk_3,
    check_turingChunk_4, check_turingChunk_5, check_turingChunk_6, check_turingChunk_7,
    check_turingChunk_8, check_turingChunk_9, check_turingChunk_10, check_turingChunk_11,
    check_turingChunk_12, check_turingChunk_13, check_turingChunk_14, check_turingChunk_15,
    check_turingChunk_16, check_turingChunk_17, check_turingChunk_18, check_turingChunk_19,
    check_turingChunk_20, check_turingChunk_21, check_turingChunk_22, check_turingChunk_23,
    check_turingChunk_24, check_turingChunk_25, check_turingChunk_26, check_turingChunk_27,
    check_turingChunk_28, check_turingChunk_29, check_turingChunk_30, Bool.and_self]

/-- The first grid point of `turingPts` is `14 / 1`. -/
theorem turingPts_head :
    (turingPts[0]'(by rw [turingPts_length]; omega)).1 = 14 ∧
    (turingPts[0]'(by rw [turingPts_length]; omega)).2.1 = 1 := by
  simp [turingPts, turingChunk_0]

/-- Adjacent grid points of `turingPts` are positive, strictly increasing, and alternate sign. -/
theorem turingPts_step (k : ℕ) (hk : k + 1 < turingPts.length) :
    0 < turingPts[k].1 ∧ 0 < turingPts[k].2.1 ∧ 0 < turingPts[k + 1].2.1 ∧
    (turingPts[k].1 : ℝ) / (turingPts[k].2.1 : ℝ) <
      (turingPts[k + 1].1 : ℝ) / (turingPts[k + 1].2.1 : ℝ) ∧
    turingPts[k].2.2.2.2 ≠ turingPts[k + 1].2.2.2.2 :=
  (checkGridStep_sound 671 1 turingPts checkGridStep_turingPts).1 k hk

/-- The last grid point of `turingPts` is `671 / 1`. -/
theorem turingPts_last :
    (turingPts[393]'(by rw [turingPts_length]; omega)).1 = 671 ∧
    (turingPts[393]'(by rw [turingPts_length]; omega)).2.1 = 1 := by
  have h := (checkGridStep_sound 671 1 turingPts checkGridStep_turingPts).2
    (by rw [turingPts_length]; omega)
  simpa [turingPts_length] using h

/-- Certified reciprocal-ordinate upper bound `∑_{k=0}^{392} 2 / t_k ≤ 7 / 2`. -/
theorem turingPts_sumInv :
    ∑ k : Fin 393,
      (2 : ℝ) / ((turingPts[k.val]'(by rw [turingPts_length]; omega)).1 /
        ((turingPts[k.val]'(by rw [turingPts_length]; omega)).2.1 : ℝ)) ≤ 7 / 2 := by
  have hpos : ∀ (k : ℕ) (hk : k + 1 < turingPts.length),
      0 < turingPts[k].1 ∧ 0 < turingPts[k].2.1 := fun k hk =>
    ⟨(turingPts_step k hk).1, (turingPts_step k hk).2.1⟩
  have hbd := sumInvDropLast_sound turingPts hpos
  have hlen1 : turingPts.length - 1 = 393 := by rw [turingPts_length]
  have hcast : ∑ k : Fin (turingPts.length - 1),
        (2 : ℝ) / ((turingPts[k.val]'(by omega)).1 / ((turingPts[k.val]'(by omega)).2.1 : ℝ)) =
      ∑ k : Fin 393,
        (2 : ℝ) / ((turingPts[k.val]'(by rw [turingPts_length]; omega)).1 /
          ((turingPts[k.val]'(by rw [turingPts_length]; omega)).2.1 : ℝ)) :=
    Finset.sum_equiv (finCongr hlen1) (fun _ => by simp) (fun _ _ => by simp)
  rw [hcast] at hbd
  have h1 : (sumInvDropLast turingPts : ℝ) ≤ 3500000000 := by
    exact_mod_cast sumInvDropLast_turingPts_le
  have hS : (fpS : ℝ) = 1000000000 := by norm_num [fpS_def]
  rw [hS] at hbd; linarith

/-- Certified lower bound `Re ζ((80 + 2k + 1)/160 + 671 i) > 1.625` for all `k < 40`. -/
theorem top_left_pt (k : ℕ) (hk : k < 40) :
    (1625000000 : ℝ) / (fpS : ℝ) <
      (riemannZeta ((((80 + 2 * k + 1 : ℕ) : ℝ) / (160 : ℝ) : ℂ) + (671 : ℂ) * I)).re := by
  have hq : k / 10 < 4 := by omega
  have hr : k % 10 < 10 := by omega
  have hkd : 80 + 2 * k + 1 = (80 + 20 * (k / 10)) + 2 * (k % 10) + 1 := by omega
  rw [hkd]
  have hstep : ∀ (j : ℕ), sCheckTopLineRange (80 + 20 * j) 160 10 160 1625000000 = true →
      (1625000000 : ℝ) / (fpS : ℝ) <
        (riemannZeta ((((80 + 20 * j + 2 * (k % 10) + 1 : ℕ) : ℝ) / (160 : ℝ) : ℂ) +
          (671 : ℂ) * I)).re := fun j hj => by
    simpa only [Nat.cast_ofNat] using sCheckTopLineRange_sound hj (k % 10) hr
  interval_cases (k / 10)
  · exact hstep 0 check_top_left_0
  · exact hstep 1 check_top_left_1
  · exact hstep 2 check_top_left_2
  · exact hstep 3 check_top_left_3

/-- Certified lower bound `Re ζ((64 + 2k + 1)/64 + 671 i) > 1` for all `k < 32`. -/
theorem top_right_pt (k : ℕ) (hk : k < 32) :
    (1000000000 : ℝ) / (fpS : ℝ) <
      (riemannZeta ((((64 + 2 * k + 1 : ℕ) : ℝ) / (64 : ℝ) : ℂ) + (671 : ℂ) * I)).re := by
  have hq : k / 8 < 4 := by omega
  have hr : k % 8 < 8 := by omega
  have hkd : 64 + 2 * k + 1 = (64 + 16 * (k / 8)) + 2 * (k % 8) + 1 := by omega
  rw [hkd]
  have hstep : ∀ (j : ℕ), sCheckTopLineRange (64 + 16 * j) 64 8 160 1000000000 = true →
      (1000000000 : ℝ) / (fpS : ℝ) <
        (riemannZeta ((((64 + 16 * j + 2 * (k % 8) + 1 : ℕ) : ℝ) / (64 : ℝ) : ℂ) +
          (671 : ℂ) * I)).re := fun j hj => by
    simpa only [Nat.cast_ofNat] using sCheckTopLineRange_sound hj (k % 8) hr
  interval_cases (k / 8)
  · exact hstep 0 check_top_right_0
  · exact hstep 1 check_top_right_1
  · exact hstep 2 check_top_right_2
  · exact hstep 3 check_top_right_3

end

end PaperLib.NumberTheory.ExplicitPrimeAbundancy
