{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.CCC.Codegen.AllocExpandPc where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpand
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore

-- Once.CCC.Codegen.AllocExpandPc._.entry-of?
d_entry'45'of'63'_12 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_entry'45'of'63'_12 ~v0 = du_entry'45'of'63'_12
du_entry'45'of'63'_12 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_entry'45'of'63'_12
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_entry'45'of'63'_228
-- Once.CCC.Codegen.AllocExpandPc._.fetch
d_fetch_14 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
d_fetch_14 ~v0 = du_fetch_14
du_fetch_14 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
du_fetch_14 = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_fetch_306
-- Once.CCC.Codegen.AllocExpandPc._.fl-at
d_fl'45'at_20 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer -> Maybe Integer
d_fl'45'at_20 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fl'45'at_188 (coe v0)
-- Once.CCC.Codegen.AllocExpandPc._.fl-go
d_fl'45'go_22 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer -> Maybe Integer
d_fl'45'go_22 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fl'45'go_186 (coe v0)
-- Once.CCC.Codegen.AllocExpandPc._.fl-label-match
d_fl'45'label'45'match_26 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer -> Maybe Integer
d_fl'45'label'45'match_26 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_fl'45'label'45'match_190
      (coe v0)
-- Once.CCC.Codegen.AllocExpandPc._.ft-at
d_ft'45'at_28 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Maybe Integer
d_ft'45'at_28 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_ft'45'at_254 (coe v0)
-- Once.CCC.Codegen.AllocExpandPc._.ft-go
d_ft'45'go_30 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Maybe Integer
d_ft'45'go_30 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_ft'45'go_252 (coe v0)
-- Once.CCC.Codegen.AllocExpandPc._.ft-match
d_ft'45'match_34 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> Maybe Integer
d_ft'45'match_34 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_ft'45'match_256 (coe v0)
-- Once.CCC.Codegen.AllocExpandPc._.label-of?
d_label'45'of'63'_36 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_label'45'of'63'_36 ~v0 = du_label'45'of'63'_36
du_label'45'of'63'_36 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_label'45'of'63'_36
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_label'45'of'63'_182
-- Once.CCC.Codegen.AllocExpandPc._.off
d_off_44 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer -> Integer
d_off_44 ~v0 v1 v2 v3 v4 = du_off_44 v1 v2 v3 v4
du_off_44 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer -> Integer
du_off_44 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> case coe v3 of
             0 -> coe (0 :: Integer)
             _ -> let v6 = subInt (coe v3) (coe (1 :: Integer)) in
                  coe
                    (coe
                       addInt
                       (coe
                          MAlonzo.Code.Data.List.Base.du_length_268
                          (MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand'45'at_170
                             (coe v0) (coe v1) (coe v4)))
                       (coe
                          du_off_44 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                          (coe v5) (coe v6)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandPc._.fetch-exp
d_fetch'45'exp_76 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fetch'45'exp_76 = erased
-- Once.CCC.Codegen.AllocExpandPc._.off-suc
d_off'45'suc_130 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_off'45'suc_130 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.off-zero
d_off'45'zero_154 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_off'45'zero_154 = erased
-- Once.CCC.Codegen.AllocExpandPc._.ExpView
d_ExpView_180 a0 a1 a2 a3 = ()
data T_ExpView_180
  = C_ev'45'alloc_188 | C_ev'45'allocT_194 | C_ev'45'free_198 |
    C_ev'45'chain_206 | C_ev'45'list_210 | C_ev'45'start_216 |
    C_ev'45'same_220
-- Once.CCC.Codegen.AllocExpandPc._.exp-view
d_exp'45'view_226 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_ExpView_180
d_exp'45'view_226 ~v0 ~v1 ~v2 v3 = du_exp'45'view_226 v3
du_exp'45'view_226 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_ExpView_180
du_exp'45'view_226 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760 v1 v2
        -> coe C_ev'45'same_220
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762 v1 v2
        -> coe C_ev'45'same_220
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3764
        -> coe C_ev'45'same_220
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3770 v1 v2 v3
        -> coe C_ev'45'same_220
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3772
        -> coe C_ev'45'same_220
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3774 v1 v2
        -> coe C_ev'45'alloc_188
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776 v1
        -> coe C_ev'45'same_220
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3668 v2
               -> coe C_ev'45'same_220
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3670 v2
               -> coe C_ev'45'same_220
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3672 v2
               -> coe C_ev'45'same_220
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3674 v2 v3 v4
               -> coe C_ev'45'same_220
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3676 v2 v3
               -> coe C_ev'45'same_220
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3678 v2
               -> coe C_ev'45'same_220
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3680 v2
               -> coe C_ev'45'same_220
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3682 v2 v3
               -> coe C_ev'45'start_216
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3684
               -> coe C_ev'45'same_220
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3686 v2
               -> coe C_ev'45'same_220
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3688 v2
               -> coe C_ev'45'same_220
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3690 v2 v3
               -> coe C_ev'45'same_220
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3692 v2
               -> coe C_ev'45'same_220
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3694 v2
               -> coe C_ev'45'same_220
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3780 v1
        -> coe C_ev'45'free_198
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3782 v1
        -> coe C_ev'45'same_220
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3784 v1 v2 v3
        -> coe C_ev'45'chain_206
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_914 v2 v3
               -> coe C_ev'45'list_210
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_916 v2 v3
               -> coe C_ev'45'list_210
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_918 v2 v3
               -> coe C_ev'45'list_210
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v2 v3
               -> coe C_ev'45'allocT_194
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_922
               -> coe C_ev'45'list_210
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v2
               -> coe C_ev'45'list_210
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'link_926 v2 v3
               -> coe C_ev'45'list_210
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandPc._.mm-cong
d_mm'45'cong_362 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> Integer) ->
  (Integer -> Integer) ->
  Maybe Integer ->
  (Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mm'45'cong_362 = erased
-- Once.CCC.Codegen.AllocExpandPc._.mm-∘
d_mm'45''8728'_378 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> Integer) ->
  (Integer -> Integer) ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mm'45''8728'_378 = erased
-- Once.CCC.Codegen.AllocExpandPc._.fl-shift
d_fl'45'shift_396 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'shift_396 = erased
-- Once.CCC.Codegen.AllocExpandPc._.fl-shiftᵃ
d_fl'45'shift'7491'_406 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'shift'7491'_406 = erased
-- Once.CCC.Codegen.AllocExpandPc._.fl-shiftᵐ
d_fl'45'shift'7504'_416 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'shift'7504'_416 = erased
-- Once.CCC.Codegen.AllocExpandPc._.NoL
d_NoL_460 a0 a1 a2 a3 = ()
data T_NoL_460 = C_nol_474
-- Once.CCC.Codegen.AllocExpandPc._.NoL.nol-f
d_nol'45'f_472 ::
  T_NoL_460 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nol'45'f_472 = erased
-- Once.CCC.Codegen.AllocExpandPc._.AllNoL
d_AllNoL_478 a0 a1 a2 a3 = ()
data T_AllNoL_478
  = C_'91''93''7482'_482 | C__'8759''7482'__488 T_AllNoL_478
-- Once.CCC.Codegen.AllocExpandPc._.nol-++
d_nol'45''43''43'_496 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  T_AllNoL_478 -> T_AllNoL_478 -> T_AllNoL_478
d_nol'45''43''43'_496 ~v0 ~v1 ~v2 v3 ~v4 v5 v6
  = du_nol'45''43''43'_496 v3 v5 v6
du_nol'45''43''43'_496 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  T_AllNoL_478 -> T_AllNoL_478 -> T_AllNoL_478
du_nol'45''43''43'_496 v0 v1 v2
  = case coe v1 of
      C_'91''93''7482'_482 -> coe v2
      C__'8759''7482'__488 v6
        -> case coe v0 of
             (:) v7 v8
               -> coe
                    C__'8759''7482'__488
                    (coe du_nol'45''43''43'_496 (coe v8) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandPc._.nol-go
d_nol'45'go_512 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  T_AllNoL_478 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nol'45'go_512 = erased
-- Once.CCC.Codegen.AllocExpandPc._.nol-at
d_nol'45'at_524 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_NoL_460 ->
  T_AllNoL_478 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nol'45'at_524 = erased
-- Once.CCC.Codegen.AllocExpandPc._.nol-mt
d_nol'45'mt_534 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_AllNoL_478 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nol'45'mt_534 = erased
-- Once.CCC.Codegen.AllocExpandPc._.lb-false
d_lb'45'false_586 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lb'45'false_586 = erased
-- Once.CCC.Codegen.AllocExpandPc._.plain
d_plain_602 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NoL_460
d_plain_602 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.absurd
d_absurd_614 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_absurd_614 = erased
-- Once.CCC.Codegen.AllocExpandPc._.heads-nol
d_heads'45'nol_626 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer -> T_AllNoL_478
d_heads'45'nol_626 ~v0 ~v1 ~v2 v3 = du_heads'45'nol_626 v3
du_heads'45'nol_626 :: Integer -> T_AllNoL_478
du_heads'45'nol_626 v0
  = case coe v0 of
      0 -> coe C_'91''93''7482'_482
      _ -> let v1 = subInt (coe v0) (coe (1 :: Integer)) in
           coe (coe C__'8759''7482'__488 (coe du_heads'45'nol_626 (coe v1)))
-- Once.CCC.Codegen.AllocExpandPc._.bump-lab
d_bump'45'lab_636 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bump'45'lab_636 = erased
-- Once.CCC.Codegen.AllocExpandPc._.alloc-nolB
d_alloc'45'nolB_656 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  T_AllNoL_478
d_alloc'45'nolB_656 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7
  = du_alloc'45'nolB_656
du_alloc'45'nolB_656 :: T_AllNoL_478
du_alloc'45'nolB_656
  = coe
      C__'8759''7482'__488
      (coe
         C__'8759''7482'__488
         (coe
            C__'8759''7482'__488
            (coe
               C__'8759''7482'__488
               (coe
                  C__'8759''7482'__488
                  (coe
                     C__'8759''7482'__488
                     (coe
                        C__'8759''7482'__488
                        (coe
                           C__'8759''7482'__488
                           (coe
                              C__'8759''7482'__488
                              (coe C__'8759''7482'__488 (coe C_'91''93''7482'_482))))))))))
-- Once.CCC.Codegen.AllocExpandPc._._.lbl
d_lbl_676 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Integer -> T_NoL_460
d_lbl_676 = erased
-- Once.CCC.Codegen.AllocExpandPc._.alloc-nol
d_alloc'45'nol_690 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  T_AllNoL_478
d_alloc'45'nol_690 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6
  = du_alloc'45'nol_690
du_alloc'45'nol_690 :: T_AllNoL_478
du_alloc'45'nol_690 = coe du_alloc'45'nolB_656
-- Once.CCC.Codegen.AllocExpandPc._.free-nol
d_free'45'nol_706 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> T_AllNoL_478
d_free'45'nol_706 ~v0 ~v1 ~v2 ~v3 = du_free'45'nol_706
du_free'45'nol_706 :: T_AllNoL_478
du_free'45'nol_706
  = coe
      C__'8759''7482'__488
      (coe
         C__'8759''7482'__488
         (coe
            C__'8759''7482'__488
            (coe
               C__'8759''7482'__488
               (coe
                  C__'8759''7482'__488
                  (coe C__'8759''7482'__488 (coe C_'91''93''7482'_482))))))
-- Once.CCC.Codegen.AllocExpandPc._.chain-nol
d_chain'45'nol_720 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> T_AllNoL_478
d_chain'45'nol_720 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_chain'45'nol_720
du_chain'45'nol_720 :: T_AllNoL_478
du_chain'45'nol_720
  = coe
      C__'8759''7482'__488
      (coe C__'8759''7482'__488 (coe C_'91''93''7482'_482))
-- Once.CCC.Codegen.AllocExpandPc._.list-nol
d_list'45'nol_734 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_912 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> T_AllNoL_478
d_list'45'nol_734 ~v0 ~v1 v2 ~v3 = du_list'45'nol_734 v2
du_list'45'nol_734 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_912 -> T_AllNoL_478
du_list'45'nol_734 v0
  = coe
      seq (coe v0) (coe C__'8759''7482'__488 (coe C_'91''93''7482'_482))
-- Once.CCC.Codegen.AllocExpandPc._.start-nol
d_start'45'nol_774 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> T_AllNoL_478
d_start'45'nol_774 ~v0 v1 ~v2 = du_start'45'nol_774 v1
du_start'45'nol_774 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  T_AllNoL_478
du_start'45'nol_774 v0
  = coe
      C__'8759''7482'__488
      (coe
         C__'8759''7482'__488
         (coe
            du_nol'45''43''43'_496
            (coe
               MAlonzo.Code.Once.CCC.Codegen.AllocExpand.du_heads_140
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_count_16 (coe v0)))
            (coe
               du_heads'45'nol_626
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_count_16 (coe v0)))
            (coe C__'8759''7482'__488 (coe C_'91''93''7482'_482))))
-- Once.CCC.Codegen.AllocExpandPc._.fl-exp
d_fl'45'exp_788 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'exp_788 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.E′
d_E'8242'_814 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_E'8242'_814 ~v0 v1 v2 ~v3 v4 ~v5 ~v6 ~v7
  = du_E'8242'_814 v1 v2 v4
du_E'8242'_814 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
du_E'8242'_814 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand'45'from_236
      (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1)) (coe v2)
-- Once.CCC.Codegen.AllocExpandPc._._.IH
d_IH_820 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_IH_820 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.past
d_past_828 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  T_AllNoL_478 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_past_828 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.kept-at
d_kept'45'at_856 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kept'45'at_856 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.kept-mt
d_kept'45'mt_862 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kept'45'mt_862 = erased
-- Once.CCC.Codegen.AllocExpandPc._._._.after
d_after_876 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_after_876 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.fl-cons
d_fl'45'cons_906 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  T_ExpView_180 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'cons_906 = erased
-- Once.CCC.Codegen.AllocExpandPc._.ft-shift
d_ft'45'shift_944 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'shift_944 = erased
-- Once.CCC.Codegen.AllocExpandPc._.ft-shiftᵃ
d_ft'45'shift'7491'_954 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'shift'7491'_954 = erased
-- Once.CCC.Codegen.AllocExpandPc._.ft-shiftᵐ
d_ft'45'shift'7504'_964 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'shift'7504'_964 = erased
-- Once.CCC.Codegen.AllocExpandPc._.NoE
d_NoE_1006 a0 a1 a2 = ()
data T_NoE_1006 = C_noe_1014
-- Once.CCC.Codegen.AllocExpandPc._.NoE.noe-f
d_noe'45'f_1012 ::
  T_NoE_1006 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_noe'45'f_1012 = erased
-- Once.CCC.Codegen.AllocExpandPc._.AllNoE
d_AllNoE_1016 a0 a1 a2 = ()
data T_AllNoE_1016
  = C_'91''93''7473'_1018 | C__'8759''7473'__1024 T_AllNoE_1016
-- Once.CCC.Codegen.AllocExpandPc._.noe-++
d_noe'45''43''43'_1030 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  T_AllNoE_1016 -> T_AllNoE_1016 -> T_AllNoE_1016
d_noe'45''43''43'_1030 ~v0 ~v1 v2 ~v3 v4 v5
  = du_noe'45''43''43'_1030 v2 v4 v5
du_noe'45''43''43'_1030 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  T_AllNoE_1016 -> T_AllNoE_1016 -> T_AllNoE_1016
du_noe'45''43''43'_1030 v0 v1 v2
  = case coe v1 of
      C_'91''93''7473'_1018 -> coe v2
      C__'8759''7473'__1024 v6
        -> case coe v0 of
             (:) v7 v8
               -> coe
                    C__'8759''7473'__1024
                    (coe du_noe'45''43''43'_1030 (coe v8) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandPc._.noe-go
d_noe'45'go_1046 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  T_AllNoE_1016 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_noe'45'go_1046 = erased
-- Once.CCC.Codegen.AllocExpandPc._.noe-at
d_noe'45'at_1058 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_NoE_1006 ->
  T_AllNoE_1016 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_noe'45'at_1058 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.absurd
d_absurd_1090 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_NoE_1006 ->
  T_AllNoE_1016 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_absurd_1090 = erased
-- Once.CCC.Codegen.AllocExpandPc._.heads-noe
d_heads'45'noe_1106 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer -> T_AllNoE_1016
d_heads'45'noe_1106 ~v0 ~v1 v2 = du_heads'45'noe_1106 v2
du_heads'45'noe_1106 :: Integer -> T_AllNoE_1016
du_heads'45'noe_1106 v0
  = case coe v0 of
      0 -> coe C_'91''93''7473'_1018
      _ -> let v1 = subInt (coe v0) (coe (1 :: Integer)) in
           coe (coe C__'8759''7473'__1024 (coe du_heads'45'noe_1106 (coe v1)))
-- Once.CCC.Codegen.AllocExpandPc._.bump-ent
d_bump'45'ent_1116 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bump'45'ent_1116 = erased
-- Once.CCC.Codegen.AllocExpandPc._.alloc-noeB
d_alloc'45'noeB_1134 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer -> T_AllNoE_1016
d_alloc'45'noeB_1134 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5
  = du_alloc'45'noeB_1134
du_alloc'45'noeB_1134 :: T_AllNoE_1016
du_alloc'45'noeB_1134
  = coe
      C__'8759''7473'__1024
      (coe
         C__'8759''7473'__1024
         (coe
            C__'8759''7473'__1024
            (coe
               C__'8759''7473'__1024
               (coe
                  C__'8759''7473'__1024
                  (coe
                     C__'8759''7473'__1024
                     (coe
                        C__'8759''7473'__1024
                        (coe
                           C__'8759''7473'__1024
                           (coe
                              C__'8759''7473'__1024
                              (coe C__'8759''7473'__1024 (coe C_'91''93''7473'_1018))))))))))
-- Once.CCC.Codegen.AllocExpandPc._.alloc-noe
d_alloc'45'noe_1150 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer -> T_AllNoE_1016
d_alloc'45'noe_1150 ~v0 ~v1 ~v2 ~v3 ~v4 = du_alloc'45'noe_1150
du_alloc'45'noe_1150 :: T_AllNoE_1016
du_alloc'45'noe_1150 = coe du_alloc'45'noeB_1134
-- Once.CCC.Codegen.AllocExpandPc._.free-noe
d_free'45'noe_1160 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer -> T_AllNoE_1016
d_free'45'noe_1160 ~v0 ~v1 ~v2 = du_free'45'noe_1160
du_free'45'noe_1160 :: T_AllNoE_1016
du_free'45'noe_1160
  = coe
      C__'8759''7473'__1024
      (coe
         C__'8759''7473'__1024
         (coe
            C__'8759''7473'__1024
            (coe
               C__'8759''7473'__1024
               (coe
                  C__'8759''7473'__1024
                  (coe C__'8759''7473'__1024 (coe C_'91''93''7473'_1018))))))
-- Once.CCC.Codegen.AllocExpandPc._.chain-noe
d_chain'45'noe_1170 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_AllNoE_1016
d_chain'45'noe_1170 ~v0 ~v1 ~v2 ~v3 ~v4 = du_chain'45'noe_1170
du_chain'45'noe_1170 :: T_AllNoE_1016
du_chain'45'noe_1170
  = coe
      C__'8759''7473'__1024
      (coe C__'8759''7473'__1024 (coe C_'91''93''7473'_1018))
-- Once.CCC.Codegen.AllocExpandPc._.list-noe
d_list'45'noe_1180 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_912 -> T_AllNoE_1016
d_list'45'noe_1180 ~v0 ~v1 v2 = du_list'45'noe_1180 v2
du_list'45'noe_1180 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_912 -> T_AllNoE_1016
du_list'45'noe_1180 v0
  = coe
      seq (coe v0)
      (coe C__'8759''7473'__1024 (coe C_'91''93''7473'_1018))
-- Once.CCC.Codegen.AllocExpandPc._.start-noe
d_start'45'noe_1204 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  T_AllNoE_1016
d_start'45'noe_1204 ~v0 v1 = du_start'45'noe_1204 v1
du_start'45'noe_1204 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  T_AllNoE_1016
du_start'45'noe_1204 v0
  = coe
      C__'8759''7473'__1024
      (coe
         C__'8759''7473'__1024
         (coe
            du_noe'45''43''43'_1030
            (coe
               MAlonzo.Code.Once.CCC.Codegen.AllocExpand.du_heads_140
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_count_16 (coe v0)))
            (coe
               du_heads'45'noe_1106
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_count_16 (coe v0)))
            (coe C__'8759''7473'__1024 (coe C_'91''93''7473'_1018))))
-- Once.CCC.Codegen.AllocExpandPc._.ft-exp
d_ft'45'exp_1216 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'exp_1216 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.E′
d_E'8242'_1238 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_E'8242'_1238 ~v0 v1 v2 ~v3 v4 ~v5 ~v6 = du_E'8242'_1238 v1 v2 v4
du_E'8242'_1238 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
du_E'8242'_1238 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand'45'from_236
      (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1)) (coe v2)
-- Once.CCC.Codegen.AllocExpandPc._._.IH
d_IH_1244 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_IH_1244 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.shifted
d_shifted_1252 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_shifted_1252 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.past
d_past_1272 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  T_AllNoE_1016 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_past_1272 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.kept-at
d_kept'45'at_1290 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kept'45'at_1290 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.kept-mt
d_kept'45'mt_1296 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kept'45'mt_1296 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.ft-cons
d_ft'45'cons_1310 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  T_ExpView_180 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'cons_1310 = erased
-- Once.CCC.Codegen.AllocExpandPc._.lb-true
d_lb'45'true_1344 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lb'45'true_1344 = erased
-- Once.CCC.Codegen.AllocExpandPc._.fl-prefix
d_fl'45'prefix_1358 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'prefix_1358 = erased
-- Once.CCC.Codegen.AllocExpandPc._.fl-prefixᵃ
d_fl'45'prefix'7491'_1372 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'prefix'7491'_1372 = erased
-- Once.CCC.Codegen.AllocExpandPc._.fl-prefixᵐ
d_fl'45'prefix'7504'_1386 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'prefix'7504'_1386 = erased
-- Once.CCC.Codegen.AllocExpandPc._.idx-ne
d_idx'45'ne_1462 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_idx'45'ne_1462 = erased
-- Once.CCC.Codegen.AllocExpandPc._.alloc-tailB
d_alloc'45'tailB_1468 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_alloc'45'tailB_1468 ~v0 v1 v2 v3 v4 v5
  = du_alloc'45'tailB_1468 v1 v2 v3 v4 v5
du_alloc'45'tailB_1468 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
du_alloc'45'tailB_1468 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_bumpI_66 v1 v3
         (coe MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_bsz_20 v0 v4))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3668
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_lb'45'done_46
                  (coe v2))))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.CCC.Codegen.AllocExpandPc._.alloc-tail
d_alloc'45'tail_1478 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_alloc'45'tail_1478 ~v0 v1 v2 v3 v4
  = du_alloc'45'tail_1478 v1 v2 v3 v4
du_alloc'45'tail_1478 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
du_alloc'45'tail_1478 v0 v1 v2 v3
  = coe
      du_alloc'45'tailB_1468 (coe v0)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v1) (coe v2)
      (coe v3)
-- Once.CCC.Codegen.AllocExpandPc._.scan-bumpB
d_scan'45'bumpB_1496 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_scan'45'bumpB_1496 = erased
-- Once.CCC.Codegen.AllocExpandPc._.scan-bump
d_scan'45'bump_1518 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_scan'45'bump_1518 = erased
-- Once.CCC.Codegen.AllocExpandPc._.scan-doneB
d_scan'45'doneB_1538 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_scan'45'doneB_1538 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.scan-past
d_scan'45'past_1556 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Integer -> Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_scan'45'past_1556 = erased
-- Once.CCC.Codegen.AllocExpandPc._.scan-done
d_scan'45'done_1570 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_scan'45'done_1570 = erased
-- Once.CCC.Codegen.AllocExpandPc._.dbl-odd
d_dbl'45'odd_1588 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_dbl'45'odd_1588 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.dbl-zero
d_dbl'45'zero_1600 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_dbl'45'zero_1600 = erased
-- Once.CCC.Codegen.AllocExpandPc._.dbl-inj
d_dbl'45'inj_1612 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_dbl'45'inj_1612 = erased
-- Once.CCC.Codegen.AllocExpandPc._.site-of
d_site'45'of_1632 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_site'45'of_1632 = erased
-- Once.CCC.Codegen.AllocExpandPc._.other-site
d_other'45'site_1674 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_other'45'site_1674 = erased
-- Once.CCC.Codegen.AllocExpandPc._.alloc-nol′B
d_alloc'45'nol'8242'B_1706 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  T_AllNoL_478
d_alloc'45'nol'8242'B_1706 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9
  = du_alloc'45'nol'8242'B_1706
du_alloc'45'nol'8242'B_1706 :: T_AllNoL_478
du_alloc'45'nol'8242'B_1706
  = coe
      C__'8759''7482'__488
      (coe
         C__'8759''7482'__488
         (coe
            C__'8759''7482'__488
            (coe
               C__'8759''7482'__488
               (coe
                  C__'8759''7482'__488
                  (coe
                     C__'8759''7482'__488
                     (coe
                        C__'8759''7482'__488
                        (coe
                           C__'8759''7482'__488
                           (coe
                              C__'8759''7482'__488
                              (coe C__'8759''7482'__488 (coe C_'91''93''7482'_482))))))))))
-- Once.CCC.Codegen.AllocExpandPc._._.lbl
d_lbl_1730 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> T_NoL_460
d_lbl_1730 = erased
-- Once.CCC.Codegen.AllocExpandPc._.alloc-nol′
d_alloc'45'nol'8242'_1748 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  T_AllNoL_478
d_alloc'45'nol'8242'_1748 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8
  = du_alloc'45'nol'8242'_1748
du_alloc'45'nol'8242'_1748 :: T_AllNoL_478
du_alloc'45'nol'8242'_1748 = coe du_alloc'45'nol'8242'B_1706
-- Once.CCC.Codegen.AllocExpandPc._.kept-nol
d_kept'45'nol_1772 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  T_NoL_460
d_kept'45'nol_1772 = erased
-- Once.CCC.Codegen.AllocExpandPc._.own-labelB
d_own'45'labelB_1814 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_own'45'labelB_1814 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.shift
d_shift_1918 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shift_1918 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13 ~v14 ~v15 v16
  = du_shift_1918 v16
du_shift_1918 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shift_1918 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) erased)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandPc._._._.alloc-label′
d_alloc'45'label'8242'_1930 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_alloc'45'label'8242'_1930 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9
                            ~v10 ~v11 ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 v19 v20
  = du_alloc'45'label'8242'_1930 v19 v20
du_alloc'45'label'8242'_1930 ::
  Integer -> Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_alloc'45'label'8242'_1930 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_alloc'45'label_38
      (coe v1) (coe v0)
-- Once.CCC.Codegen.AllocExpandPc._._.t≢
d_t'8802'_1936 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_t'8802'_1936 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.here-nol
d_here'45'nol_1944 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Integer -> T_ExpView_180 -> T_AllNoL_478
d_here'45'nol_1944 ~v0 v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                   ~v12 ~v13 ~v14 ~v15 v16
  = du_here'45'nol_1944 v1 v3 v16
du_here'45'nol_1944 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_ExpView_180 -> T_AllNoL_478
du_here'45'nol_1944 v0 v1 v2
  = case coe v2 of
      C_ev'45'alloc_188 -> coe du_alloc'45'nol'8242'_1748
      C_ev'45'allocT_194 -> coe du_alloc'45'nol'8242'B_1706
      C_ev'45'free_198 -> coe du_free'45'nol_706
      C_ev'45'chain_206 -> coe du_chain'45'nol_720
      C_ev'45'list_210
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786 v5
               -> coe du_list'45'nol_734 (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ev'45'start_216
        -> coe C__'8759''7482'__488 (coe du_start'45'nol_774 (coe v0))
      C_ev'45'same_220
        -> coe C__'8759''7482'__488 (coe C_'91''93''7482'_482)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandPc._.own-label
d_own'45'label_2010 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_own'45'label_2010 = erased
-- Once.CCC.Codegen.AllocExpandPc._.fetch-none
d_fetch'45'none_2024 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fetch'45'none_2024 = erased
