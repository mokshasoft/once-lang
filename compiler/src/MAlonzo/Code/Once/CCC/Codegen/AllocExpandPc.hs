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
                          (MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand'45'at_138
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
  = C_ev'45'alloc_188 | C_ev'45'free_192 | C_ev'45'chain_200 |
    C_ev'45'list_204 | C_ev'45'start_210 | C_ev'45'same_214
-- Once.CCC.Codegen.AllocExpandPc._.exp-view
d_exp'45'view_220 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_ExpView_180
d_exp'45'view_220 ~v0 ~v1 ~v2 v3 = du_exp'45'view_220 v3
du_exp'45'view_220 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_ExpView_180
du_exp'45'view_220 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760 v1 v2
        -> coe C_ev'45'same_214
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762 v1 v2
        -> coe C_ev'45'same_214
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3764
        -> coe C_ev'45'same_214
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3770 v1 v2 v3
        -> coe C_ev'45'same_214
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3772
        -> coe C_ev'45'same_214
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3774 v1 v2
        -> coe C_ev'45'alloc_188
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776 v1
        -> coe C_ev'45'same_214
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3668 v2
               -> coe C_ev'45'same_214
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3670 v2
               -> coe C_ev'45'same_214
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3672 v2
               -> coe C_ev'45'same_214
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3674 v2 v3 v4
               -> coe C_ev'45'same_214
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3676 v2 v3
               -> coe C_ev'45'same_214
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3678 v2
               -> coe C_ev'45'same_214
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3680 v2
               -> coe C_ev'45'same_214
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3682 v2 v3
               -> coe C_ev'45'start_210
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3684
               -> coe C_ev'45'same_214
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3686 v2
               -> coe C_ev'45'same_214
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3688 v2
               -> coe C_ev'45'same_214
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3690 v2 v3
               -> coe C_ev'45'same_214
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3692 v2
               -> coe C_ev'45'same_214
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3694 v2
               -> coe C_ev'45'same_214
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3780 v1
        -> coe C_ev'45'free_192
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3782 v1
        -> coe C_ev'45'same_214
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3784 v1 v2 v3
        -> coe C_ev'45'chain_200
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786 v1
        -> coe C_ev'45'list_204
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandPc._.mm-cong
d_mm'45'cong_324 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> Integer) ->
  (Integer -> Integer) ->
  Maybe Integer ->
  (Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mm'45'cong_324 = erased
-- Once.CCC.Codegen.AllocExpandPc._.mm-∘
d_mm'45''8728'_340 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> Integer) ->
  (Integer -> Integer) ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mm'45''8728'_340 = erased
-- Once.CCC.Codegen.AllocExpandPc._.fl-shift
d_fl'45'shift_358 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'shift_358 = erased
-- Once.CCC.Codegen.AllocExpandPc._.fl-shiftᵃ
d_fl'45'shift'7491'_368 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'shift'7491'_368 = erased
-- Once.CCC.Codegen.AllocExpandPc._.fl-shiftᵐ
d_fl'45'shift'7504'_378 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'shift'7504'_378 = erased
-- Once.CCC.Codegen.AllocExpandPc._.NoL
d_NoL_422 a0 a1 a2 a3 = ()
data T_NoL_422 = C_nol_436
-- Once.CCC.Codegen.AllocExpandPc._.NoL.nol-f
d_nol'45'f_434 ::
  T_NoL_422 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nol'45'f_434 = erased
-- Once.CCC.Codegen.AllocExpandPc._.AllNoL
d_AllNoL_440 a0 a1 a2 a3 = ()
data T_AllNoL_440
  = C_'91''93''7482'_444 | C__'8759''7482'__450 T_AllNoL_440
-- Once.CCC.Codegen.AllocExpandPc._.nol-++
d_nol'45''43''43'_458 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  T_AllNoL_440 -> T_AllNoL_440 -> T_AllNoL_440
d_nol'45''43''43'_458 ~v0 ~v1 ~v2 v3 ~v4 v5 v6
  = du_nol'45''43''43'_458 v3 v5 v6
du_nol'45''43''43'_458 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  T_AllNoL_440 -> T_AllNoL_440 -> T_AllNoL_440
du_nol'45''43''43'_458 v0 v1 v2
  = case coe v1 of
      C_'91''93''7482'_444 -> coe v2
      C__'8759''7482'__450 v6
        -> case coe v0 of
             (:) v7 v8
               -> coe
                    C__'8759''7482'__450
                    (coe du_nol'45''43''43'_458 (coe v8) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandPc._.nol-go
d_nol'45'go_474 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  T_AllNoL_440 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nol'45'go_474 = erased
-- Once.CCC.Codegen.AllocExpandPc._.nol-at
d_nol'45'at_486 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_NoL_422 ->
  T_AllNoL_440 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nol'45'at_486 = erased
-- Once.CCC.Codegen.AllocExpandPc._.nol-mt
d_nol'45'mt_496 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_AllNoL_440 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nol'45'mt_496 = erased
-- Once.CCC.Codegen.AllocExpandPc._.lb-false
d_lb'45'false_548 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lb'45'false_548 = erased
-- Once.CCC.Codegen.AllocExpandPc._.plain
d_plain_564 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NoL_422
d_plain_564 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.absurd
d_absurd_576 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_absurd_576 = erased
-- Once.CCC.Codegen.AllocExpandPc._.heads-nol
d_heads'45'nol_588 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer -> T_AllNoL_440
d_heads'45'nol_588 ~v0 ~v1 ~v2 v3 = du_heads'45'nol_588 v3
du_heads'45'nol_588 :: Integer -> T_AllNoL_440
du_heads'45'nol_588 v0
  = case coe v0 of
      0 -> coe C_'91''93''7482'_444
      _ -> let v1 = subInt (coe v0) (coe (1 :: Integer)) in
           coe (coe C__'8759''7482'__450 (coe du_heads'45'nol_588 (coe v1)))
-- Once.CCC.Codegen.AllocExpandPc._.alloc-nol
d_alloc'45'nol_600 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  T_AllNoL_440
d_alloc'45'nol_600 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6
  = du_alloc'45'nol_600
du_alloc'45'nol_600 :: T_AllNoL_440
du_alloc'45'nol_600
  = coe
      C__'8759''7482'__450
      (coe
         C__'8759''7482'__450
         (coe
            C__'8759''7482'__450
            (coe
               C__'8759''7482'__450
               (coe
                  C__'8759''7482'__450
                  (coe
                     C__'8759''7482'__450
                     (coe
                        C__'8759''7482'__450
                        (coe
                           C__'8759''7482'__450
                           (coe
                              C__'8759''7482'__450
                              (coe C__'8759''7482'__450 (coe C_'91''93''7482'_444))))))))))
-- Once.CCC.Codegen.AllocExpandPc._._.lbl
d_lbl_618 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Integer -> T_NoL_422
d_lbl_618 = erased
-- Once.CCC.Codegen.AllocExpandPc._.free-nol
d_free'45'nol_628 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> T_AllNoL_440
d_free'45'nol_628 ~v0 ~v1 ~v2 ~v3 = du_free'45'nol_628
du_free'45'nol_628 :: T_AllNoL_440
du_free'45'nol_628
  = coe
      C__'8759''7482'__450
      (coe
         C__'8759''7482'__450
         (coe
            C__'8759''7482'__450
            (coe
               C__'8759''7482'__450
               (coe
                  C__'8759''7482'__450
                  (coe C__'8759''7482'__450 (coe C_'91''93''7482'_444))))))
-- Once.CCC.Codegen.AllocExpandPc._.chain-nol
d_chain'45'nol_642 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> T_AllNoL_440
d_chain'45'nol_642 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_chain'45'nol_642
du_chain'45'nol_642 :: T_AllNoL_440
du_chain'45'nol_642
  = coe
      C__'8759''7482'__450
      (coe C__'8759''7482'__450 (coe C_'91''93''7482'_444))
-- Once.CCC.Codegen.AllocExpandPc._.list-nol
d_list'45'nol_656 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_912 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> T_AllNoL_440
d_list'45'nol_656 ~v0 ~v1 v2 ~v3 = du_list'45'nol_656 v2
du_list'45'nol_656 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_912 -> T_AllNoL_440
du_list'45'nol_656 v0
  = coe
      seq (coe v0) (coe C__'8759''7482'__450 (coe C_'91''93''7482'_444))
-- Once.CCC.Codegen.AllocExpandPc._.start-nol
d_start'45'nol_696 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> T_AllNoL_440
d_start'45'nol_696 ~v0 v1 ~v2 = du_start'45'nol_696 v1
du_start'45'nol_696 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  T_AllNoL_440
du_start'45'nol_696 v0
  = coe
      C__'8759''7482'__450
      (coe
         C__'8759''7482'__450
         (coe
            du_nol'45''43''43'_458
            (coe
               MAlonzo.Code.Once.CCC.Codegen.AllocExpand.du_heads_108
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_count_16 (coe v0)))
            (coe
               du_heads'45'nol_588
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_count_16 (coe v0)))
            (coe C__'8759''7482'__450 (coe C_'91''93''7482'_444))))
-- Once.CCC.Codegen.AllocExpandPc._.fl-exp
d_fl'45'exp_710 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'exp_710 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.E′
d_E'8242'_736 ::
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
d_E'8242'_736 ~v0 v1 v2 ~v3 v4 ~v5 ~v6 ~v7
  = du_E'8242'_736 v1 v2 v4
du_E'8242'_736 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
du_E'8242'_736 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand'45'from_172
      (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1)) (coe v2)
-- Once.CCC.Codegen.AllocExpandPc._._.IH
d_IH_742 ::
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
d_IH_742 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.past
d_past_750 ::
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
  T_AllNoL_440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_past_750 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.kept-at
d_kept'45'at_778 ::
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
d_kept'45'at_778 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.kept-mt
d_kept'45'mt_784 ::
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
d_kept'45'mt_784 = erased
-- Once.CCC.Codegen.AllocExpandPc._._._.after
d_after_798 ::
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
d_after_798 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.fl-cons
d_fl'45'cons_828 ::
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
d_fl'45'cons_828 = erased
-- Once.CCC.Codegen.AllocExpandPc._.ft-shift
d_ft'45'shift_858 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'shift_858 = erased
-- Once.CCC.Codegen.AllocExpandPc._.ft-shiftᵃ
d_ft'45'shift'7491'_868 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'shift'7491'_868 = erased
-- Once.CCC.Codegen.AllocExpandPc._.ft-shiftᵐ
d_ft'45'shift'7504'_878 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'shift'7504'_878 = erased
-- Once.CCC.Codegen.AllocExpandPc._.NoE
d_NoE_920 a0 a1 a2 = ()
data T_NoE_920 = C_noe_928
-- Once.CCC.Codegen.AllocExpandPc._.NoE.noe-f
d_noe'45'f_926 ::
  T_NoE_920 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_noe'45'f_926 = erased
-- Once.CCC.Codegen.AllocExpandPc._.AllNoE
d_AllNoE_930 a0 a1 a2 = ()
data T_AllNoE_930
  = C_'91''93''7473'_932 | C__'8759''7473'__938 T_AllNoE_930
-- Once.CCC.Codegen.AllocExpandPc._.noe-++
d_noe'45''43''43'_944 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  T_AllNoE_930 -> T_AllNoE_930 -> T_AllNoE_930
d_noe'45''43''43'_944 ~v0 ~v1 v2 ~v3 v4 v5
  = du_noe'45''43''43'_944 v2 v4 v5
du_noe'45''43''43'_944 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  T_AllNoE_930 -> T_AllNoE_930 -> T_AllNoE_930
du_noe'45''43''43'_944 v0 v1 v2
  = case coe v1 of
      C_'91''93''7473'_932 -> coe v2
      C__'8759''7473'__938 v6
        -> case coe v0 of
             (:) v7 v8
               -> coe
                    C__'8759''7473'__938
                    (coe du_noe'45''43''43'_944 (coe v8) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandPc._.noe-go
d_noe'45'go_960 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  T_AllNoE_930 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_noe'45'go_960 = erased
-- Once.CCC.Codegen.AllocExpandPc._.noe-at
d_noe'45'at_972 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_NoE_920 ->
  T_AllNoE_930 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_noe'45'at_972 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.absurd
d_absurd_1004 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_NoE_920 ->
  T_AllNoE_930 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_absurd_1004 = erased
-- Once.CCC.Codegen.AllocExpandPc._.heads-noe
d_heads'45'noe_1020 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer -> T_AllNoE_930
d_heads'45'noe_1020 ~v0 ~v1 v2 = du_heads'45'noe_1020 v2
du_heads'45'noe_1020 :: Integer -> T_AllNoE_930
du_heads'45'noe_1020 v0
  = case coe v0 of
      0 -> coe C_'91''93''7473'_932
      _ -> let v1 = subInt (coe v0) (coe (1 :: Integer)) in
           coe (coe C__'8759''7473'__938 (coe du_heads'45'noe_1020 (coe v1)))
-- Once.CCC.Codegen.AllocExpandPc._.alloc-noe
d_alloc'45'noe_1030 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer -> T_AllNoE_930
d_alloc'45'noe_1030 ~v0 ~v1 ~v2 ~v3 ~v4 = du_alloc'45'noe_1030
du_alloc'45'noe_1030 :: T_AllNoE_930
du_alloc'45'noe_1030
  = coe
      C__'8759''7473'__938
      (coe
         C__'8759''7473'__938
         (coe
            C__'8759''7473'__938
            (coe
               C__'8759''7473'__938
               (coe
                  C__'8759''7473'__938
                  (coe
                     C__'8759''7473'__938
                     (coe
                        C__'8759''7473'__938
                        (coe
                           C__'8759''7473'__938
                           (coe
                              C__'8759''7473'__938
                              (coe C__'8759''7473'__938 (coe C_'91''93''7473'_932))))))))))
-- Once.CCC.Codegen.AllocExpandPc._.free-noe
d_free'45'noe_1040 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer -> T_AllNoE_930
d_free'45'noe_1040 ~v0 ~v1 ~v2 = du_free'45'noe_1040
du_free'45'noe_1040 :: T_AllNoE_930
du_free'45'noe_1040
  = coe
      C__'8759''7473'__938
      (coe
         C__'8759''7473'__938
         (coe
            C__'8759''7473'__938
            (coe
               C__'8759''7473'__938
               (coe
                  C__'8759''7473'__938
                  (coe C__'8759''7473'__938 (coe C_'91''93''7473'_932))))))
-- Once.CCC.Codegen.AllocExpandPc._.chain-noe
d_chain'45'noe_1050 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_AllNoE_930
d_chain'45'noe_1050 ~v0 ~v1 ~v2 ~v3 ~v4 = du_chain'45'noe_1050
du_chain'45'noe_1050 :: T_AllNoE_930
du_chain'45'noe_1050
  = coe
      C__'8759''7473'__938
      (coe C__'8759''7473'__938 (coe C_'91''93''7473'_932))
-- Once.CCC.Codegen.AllocExpandPc._.list-noe
d_list'45'noe_1060 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_912 -> T_AllNoE_930
d_list'45'noe_1060 ~v0 ~v1 v2 = du_list'45'noe_1060 v2
du_list'45'noe_1060 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_912 -> T_AllNoE_930
du_list'45'noe_1060 v0
  = coe
      seq (coe v0) (coe C__'8759''7473'__938 (coe C_'91''93''7473'_932))
-- Once.CCC.Codegen.AllocExpandPc._.start-noe
d_start'45'noe_1084 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  T_AllNoE_930
d_start'45'noe_1084 ~v0 v1 = du_start'45'noe_1084 v1
du_start'45'noe_1084 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  T_AllNoE_930
du_start'45'noe_1084 v0
  = coe
      C__'8759''7473'__938
      (coe
         C__'8759''7473'__938
         (coe
            du_noe'45''43''43'_944
            (coe
               MAlonzo.Code.Once.CCC.Codegen.AllocExpand.du_heads_108
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_count_16 (coe v0)))
            (coe
               du_heads'45'noe_1020
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_count_16 (coe v0)))
            (coe C__'8759''7473'__938 (coe C_'91''93''7473'_932))))
-- Once.CCC.Codegen.AllocExpandPc._.ft-exp
d_ft'45'exp_1096 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'exp_1096 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.E′
d_E'8242'_1118 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_E'8242'_1118 ~v0 v1 v2 ~v3 v4 ~v5 ~v6 = du_E'8242'_1118 v1 v2 v4
du_E'8242'_1118 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
du_E'8242'_1118 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand'45'from_172
      (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1)) (coe v2)
-- Once.CCC.Codegen.AllocExpandPc._._.IH
d_IH_1124 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_IH_1124 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.shifted
d_shifted_1132 ::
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
d_shifted_1132 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.past
d_past_1152 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  T_AllNoE_930 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_past_1152 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.kept-at
d_kept'45'at_1170 ::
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
d_kept'45'at_1170 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.kept-mt
d_kept'45'mt_1176 ::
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
d_kept'45'mt_1176 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.ft-cons
d_ft'45'cons_1190 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  T_ExpView_180 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ft'45'cons_1190 = erased
-- Once.CCC.Codegen.AllocExpandPc._.lb-true
d_lb'45'true_1216 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lb'45'true_1216 = erased
-- Once.CCC.Codegen.AllocExpandPc._.fl-prefix
d_fl'45'prefix_1230 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'prefix_1230 = erased
-- Once.CCC.Codegen.AllocExpandPc._.fl-prefixᵃ
d_fl'45'prefix'7491'_1244 ::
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
d_fl'45'prefix'7491'_1244 = erased
-- Once.CCC.Codegen.AllocExpandPc._.fl-prefixᵐ
d_fl'45'prefix'7504'_1258 ::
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
d_fl'45'prefix'7504'_1258 = erased
-- Once.CCC.Codegen.AllocExpandPc._.idx-ne
d_idx'45'ne_1334 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_idx'45'ne_1334 = erased
-- Once.CCC.Codegen.AllocExpandPc._.alloc-tail
d_alloc'45'tail_1340 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_alloc'45'tail_1340 ~v0 v1 v2 v3 v4
  = du_alloc'45'tail_1340 v1 v2 v3 v4
du_alloc'45'tail_1340 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
du_alloc'45'tail_1340 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3774
         (coe v2)
         (coe MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_bsz_20 v0 v3))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3668
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_lb'45'done_46
                  (coe v1))))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.CCC.Codegen.AllocExpandPc._.scan-bump
d_scan'45'bump_1356 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_scan'45'bump_1356 = erased
-- Once.CCC.Codegen.AllocExpandPc._.scan-done
d_scan'45'done_1376 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_scan'45'done_1376 = erased
-- Once.CCC.Codegen.AllocExpandPc._.dbl-odd
d_dbl'45'odd_1398 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_dbl'45'odd_1398 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.dbl-zero
d_dbl'45'zero_1410 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_dbl'45'zero_1410 = erased
-- Once.CCC.Codegen.AllocExpandPc._.dbl-inj
d_dbl'45'inj_1422 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_dbl'45'inj_1422 = erased
-- Once.CCC.Codegen.AllocExpandPc._.site-of
d_site'45'of_1442 ::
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
d_site'45'of_1442 = erased
-- Once.CCC.Codegen.AllocExpandPc._.other-site
d_other'45'site_1484 ::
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
d_other'45'site_1484 = erased
-- Once.CCC.Codegen.AllocExpandPc._.alloc-nol′
d_alloc'45'nol'8242'_1514 ::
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
  T_AllNoL_440
d_alloc'45'nol'8242'_1514 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8
  = du_alloc'45'nol'8242'_1514
du_alloc'45'nol'8242'_1514 :: T_AllNoL_440
du_alloc'45'nol'8242'_1514
  = coe
      C__'8759''7482'__450
      (coe
         C__'8759''7482'__450
         (coe
            C__'8759''7482'__450
            (coe
               C__'8759''7482'__450
               (coe
                  C__'8759''7482'__450
                  (coe
                     C__'8759''7482'__450
                     (coe
                        C__'8759''7482'__450
                        (coe
                           C__'8759''7482'__450
                           (coe
                              C__'8759''7482'__450
                              (coe C__'8759''7482'__450 (coe C_'91''93''7482'_444))))))))))
-- Once.CCC.Codegen.AllocExpandPc._._.lbl
d_lbl_1536 ::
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
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> T_NoL_422
d_lbl_1536 = erased
-- Once.CCC.Codegen.AllocExpandPc._.kept-nol
d_kept'45'nol_1552 ::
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
  T_NoL_422
d_kept'45'nol_1552 = erased
-- Once.CCC.Codegen.AllocExpandPc._.own-label
d_own'45'label_1592 ::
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
d_own'45'label_1592 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.shift
d_shift_1668 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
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
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_shift_1668 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13 ~v14 v15
  = du_shift_1668 v15
du_shift_1668 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_shift_1668 v0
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
d_alloc'45'label'8242'_1680 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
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
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_alloc'45'label'8242'_1680 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9
                            ~v10 ~v11 ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 v18 v19
  = du_alloc'45'label'8242'_1680 v18 v19
du_alloc'45'label'8242'_1680 ::
  Integer -> Integer -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_alloc'45'label'8242'_1680 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_alloc'45'label_38
      (coe v1) (coe v0)
-- Once.CCC.Codegen.AllocExpandPc._._.t≢
d_t'8802'_1686 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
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
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_t'8802'_1686 = erased
-- Once.CCC.Codegen.AllocExpandPc._._.here-nol
d_here'45'nol_1694 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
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
  Integer -> T_ExpView_180 -> T_AllNoL_440
d_here'45'nol_1694 ~v0 v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                   ~v12 ~v13 ~v14 v15
  = du_here'45'nol_1694 v1 v3 v15
du_here'45'nol_1694 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_ExpView_180 -> T_AllNoL_440
du_here'45'nol_1694 v0 v1 v2
  = case coe v2 of
      C_ev'45'alloc_188 -> coe du_alloc'45'nol'8242'_1514
      C_ev'45'free_192 -> coe du_free'45'nol_628
      C_ev'45'chain_200 -> coe du_chain'45'nol_642
      C_ev'45'list_204
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786 v4
               -> coe du_list'45'nol_656 (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ev'45'start_210
        -> coe C__'8759''7482'__450 (coe du_start'45'nol_696 (coe v0))
      C_ev'45'same_214
        -> coe C__'8759''7482'__450 (coe C_'91''93''7482'_444)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandPc._.fetch-none
d_fetch'45'none_1738 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fetch'45'none_1738 = erased
