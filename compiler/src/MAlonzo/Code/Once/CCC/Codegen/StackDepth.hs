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

module MAlonzo.Code.Once.CCC.Codegen.StackDepth where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.Arith.Machine.Compile
import qualified MAlonzo.Code.Once.Arith.Machine.IR
import qualified MAlonzo.Code.Once.Arith.Machine.Shape
import qualified MAlonzo.Code.Once.Arith.Type
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpand
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.Footprint
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.CCC.Codegen.StackDepth.block-scratch
d_block'45'scratch_12 ::
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  MAlonzo.Code.Once.Arith.Type.T_NumType_6 ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 -> Integer
d_block'45'scratch_12 ~v0 v1 v2 = du_block'45'scratch_12 v1 v2
du_block'45'scratch_12 ::
  MAlonzo.Code.Once.Arith.Type.T_NumType_6 ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 -> Integer
du_block'45'scratch_12 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.Arith.Type.C_NInt_8
        -> coe
             MAlonzo.Code.Once.Arith.Machine.Compile.du_required'45'scratch_14
             (coe
                MAlonzo.Code.Once.Arith.Machine.Compile.du_normalize_322 (coe v1))
      MAlonzo.Code.Once.Arith.Type.C_NFloat_10
        -> coe
             MAlonzo.Code.Once.Arith.Machine.Compile.du_required'45'scratch_14
             (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.sigop-call-words
d_sigop'45'call'45'words_18 :: Integer
d_sigop'45'call'45'words_18 = coe (5 :: Integer)
-- Once.CCC.Codegen.StackDepth.callee-window-words
d_callee'45'window'45'words_20 :: Integer
d_callee'45'window'45'words_20 = coe (64 :: Integer)
-- Once.CCC.Codegen.StackDepth.call-words
d_call'45'words_28 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> Integer
d_call'45'words_28 ~v0 ~v1 ~v2 v3 = du_call'45'words_28 v3
du_call'45'words_28 ::
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> Integer
du_call'45'words_28 v0
  = case coe v0 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v1
        -> coe d_sigop'45'call'45'words_18
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v1
        -> coe d_callee'45'window'45'words_20
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.sigop-scratch
d_sigop'45'scratch_34 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Integer
d_sigop'45'scratch_34 ~v0 ~v1 v2 = du_sigop'45'scratch_34 v2
du_sigop'45'scratch_34 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Integer
du_sigop'45'scratch_34 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v2 v3 v4
           -> coe du_block'45'scratch_12 (coe v3) (coe v4)
         _ -> coe v1)
-- Once.CCC.Codegen.StackDepth.sigop-need
d_sigop'45'need_42 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Integer
d_sigop'45'need_42 ~v0 ~v1 v2 = du_sigop'45'need_42 v2
du_sigop'45'need_42 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Integer
du_sigop'45'need_42 v0
  = coe
      addInt
      (coe
         du_sigop'45'scratch_34
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v0)))
      (coe
         du_call'45'words_28
         (coe
            MAlonzo.Code.Once.SigOp.Info.du_sigop'45'owner_274
            (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v0))))
-- Once.CCC.Codegen.StackDepth.Owner
d_Owner_46 = ()
data T_Owner_46
  = C_o'45'start_48 |
    C_o'45'entry_50 MAlonzo.Code.Once.CCC.Label.T_EntryId_22
-- Once.CCC.Codegen.StackDepth._≡ᵇᴼ_
d__'8801''7495''7484'__52 :: T_Owner_46 -> T_Owner_46 -> Bool
d__'8801''7495''7484'__52 v0 v1
  = case coe v0 of
      C_o'45'start_48
        -> case coe v1 of
             C_o'45'start_48 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             C_o'45'entry_50 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      C_o'45'entry_50 v2
        -> case coe v1 of
             C_o'45'start_48 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             C_o'45'entry_50 v3
               -> coe
                    MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7473'__136 (coe v2)
                    (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.≡ᵇᴼ-true
d_'8801''7495''7484''45'true_62 ::
  T_Owner_46 ->
  T_Owner_46 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''7484''45'true_62 = erased
-- Once.CCC.Codegen.StackDepth.Kind
d_Kind_70 = ()
data T_Kind_70
  = C_k'45'call_72 MAlonzo.Code.Once.CCC.Label.T_EntryId_22 |
    C_k'45'clo_74 | C_k'45'sig_76 Integer |
    C_k'45'entry_78 MAlonzo.Code.Once.CCC.Label.T_EntryId_22 Integer |
    C_k'45'label_80 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_k'45'jump_82 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_k'45'branch_84 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_k'45'ret_86 | C_k'45'start_88 Integer | C_k'45'none_90
-- Once.CCC.Codegen.StackDepth.kindC
d_kindC_92 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_2912 -> T_Kind_70
d_kindC_92 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_2914 v1
        -> coe C_k'45'label_80 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_2916 v1
        -> coe C_k'45'jump_82 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_2918 v1
        -> coe C_k'45'branch_84 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_2920 v1 v2 v3
        -> coe C_k'45'branch_84 (coe v3)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_2922 v1 v2
        -> coe C_k'45'entry_78 (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_2924 v1
        -> coe C_k'45'ret_86
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_2926 v1
        -> coe
             C_k'45'call_72
             (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_2928 v1 v2
        -> coe C_k'45'start_88 (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_2930
        -> coe C_k'45'ret_86
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.kind-plain
d_kind'45'plain_110 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  T_Kind_70
d_kind'45'plain_110 v0
  = let v1 = coe C_k'45'none_90 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3000
           -> coe C_k'45'clo_74
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3006 v2 v3 v4
           -> coe C_k'45'sig_76 (coe du_sigop'45'need_42 (coe v4))
         _ -> coe v1)
-- Once.CCC.Codegen.StackDepth.kind-at
d_kind'45'at_114 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_2912 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  T_Kind_70
d_kind'45'at_114 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe d_kindC_92 (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe d_kind'45'plain_110 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.kind
d_kind_120 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  T_Kind_70
d_kind_120 v0
  = coe
      d_kind'45'at_114
      (coe
         MAlonzo.Code.Once.CCC.Machine.Footprint.d_ctrl'45'of_16 (coe v0))
      (coe v0)
-- Once.CCC.Codegen.StackDepth.own-k
d_own'45'k_124 :: T_Owner_46 -> T_Kind_70 -> T_Owner_46
d_own'45'k_124 v0 v1
  = case coe v1 of
      C_k'45'call_72 v2 -> coe v0
      C_k'45'clo_74 -> coe v0
      C_k'45'sig_76 v2 -> coe v0
      C_k'45'entry_78 v2 v3 -> coe C_o'45'entry_50 (coe v2)
      C_k'45'label_80 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7477'__58 (coe v2)
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_skip'45'label_188))
             (coe C_o'45'start_48) (coe v0)
      C_k'45'jump_82 v2 -> coe v0
      C_k'45'branch_84 v2 -> coe v0
      C_k'45'ret_86 -> coe v0
      C_k'45'start_88 v2 -> coe v0
      C_k'45'none_90 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.own
d_own_150 ::
  T_Owner_46 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  T_Owner_46
d_own_150 v0 v1
  = coe d_own'45'k_124 (coe v0) (coe d_kind_120 (coe v1))
-- Once.CCC.Codegen.StackDepth.entry-k
d_entry'45'k_156 :: T_Kind_70 -> Bool
d_entry'45'k_156 v0
  = case coe v0 of
      C_k'45'call_72 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'clo_74 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'sig_76 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'entry_78 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_k'45'label_80 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'jump_82 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'branch_84 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'ret_86 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'start_88 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'none_90 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.entry-plain
d_entry'45'plain_160 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_entry'45'plain_160 = erased
-- Once.CCC.Codegen.StackDepth.entry-other
d_entry'45'other_164 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_entry'45'other_164 = erased
-- Once.CCC.Codegen.StackDepth.frame-k
d_frame'45'k_172 :: T_Kind_70 -> Integer
d_frame'45'k_172 v0
  = case coe v0 of
      C_k'45'call_72 v1 -> coe (0 :: Integer)
      C_k'45'clo_74 -> coe (0 :: Integer)
      C_k'45'sig_76 v1 -> coe (0 :: Integer)
      C_k'45'entry_78 v1 v2 -> coe v2
      C_k'45'label_80 v1 -> coe (0 :: Integer)
      C_k'45'jump_82 v1 -> coe (0 :: Integer)
      C_k'45'branch_84 v1 -> coe (0 :: Integer)
      C_k'45'ret_86 -> coe (0 :: Integer)
      C_k'45'start_88 v1 -> coe (0 :: Integer)
      C_k'45'none_90 -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.falls-k
d_falls'45'k_176 :: T_Kind_70 -> Bool
d_falls'45'k_176 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v0 of
         C_k'45'jump_82 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
         C_k'45'ret_86 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
         _ -> coe v1)
-- Once.CCC.Codegen.StackDepth.frame-other
d_frame'45'other_180 ::
  T_Kind_70 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_frame'45'other_180 = erased
-- Once.CCC.Codegen.StackDepth.before-from
d_before'45'from_182 ::
  T_Owner_46 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  Integer -> T_Owner_46
d_before'45'from_182 v0 v1 v2
  = case coe v1 of
      [] -> coe v0
      (:) v3 v4
        -> case coe v2 of
             0 -> coe v0
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe
                    (coe
                       d_before'45'from_182 (coe d_own_150 (coe v0) (coe v3)) (coe v4)
                       (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.owner-from
d_owner'45'from_200 ::
  T_Owner_46 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  Integer -> T_Owner_46
d_owner'45'from_200 v0 v1 v2
  = case coe v1 of
      [] -> coe v0
      (:) v3 v4
        -> case coe v2 of
             0 -> coe d_own_150 (coe v0) (coe v3)
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe
                    (coe
                       d_owner'45'from_200 (coe d_own_150 (coe v0) (coe v3)) (coe v4)
                       (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.owner
d_owner_218 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  Integer -> T_Owner_46
d_owner_218 = coe d_owner'45'from_200 (coe C_o'45'start_48)
-- Once.CCC.Codegen.StackDepth.at
d_at_220 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994
d_at_220 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe d_at_220 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.owner-from-suc
d_owner'45'from'45'suc_236 ::
  T_Owner_46 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_owner'45'from'45'suc_236 = erased
-- Once.CCC.Codegen.StackDepth.owner-from-end
d_owner'45'from'45'end_266 ::
  T_Owner_46 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_owner'45'from'45'end_266 = erased
-- Once.CCC.Codegen.StackDepth.Depths
d_Depths_294 = ()
data T_Depths_294
  = C_depths_328 (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool)
                 (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer)
                 (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer) Integer
                 (T_Owner_46 -> Bool) Integer Bool
                 (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> T_Owner_46)
-- Once.CCC.Codegen.StackDepth.Depths.bnd
d_bnd_312 ::
  T_Depths_294 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_bnd_312 v0
  = case coe v0 of
      C_depths_328 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.dep
d_dep_314 ::
  T_Depths_294 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer
d_dep_314 v0
  = case coe v0 of
      C_depths_328 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.past
d_past_316 ::
  T_Depths_294 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer
d_past_316 v0
  = case coe v0 of
      C_depths_328 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.past₀
d_past'8320'_318 :: T_Depths_294 -> Integer
d_past'8320'_318 v0
  = case coe v0 of
      C_depths_328 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.clo-chk
d_clo'45'chk_320 :: T_Depths_294 -> T_Owner_46 -> Bool
d_clo'45'chk_320 v0
  = case coe v0 of
      C_depths_328 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.clo-dep
d_clo'45'dep_322 :: T_Depths_294 -> Integer
d_clo'45'dep_322 v0
  = case coe v0 of
      C_depths_328 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.sig-chk
d_sig'45'chk_324 :: T_Depths_294 -> Bool
d_sig'45'chk_324 v0
  = case coe v0 of
      C_depths_328 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.lown
d_lown_326 ::
  T_Depths_294 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> T_Owner_46
d_lown_326 v0
  = case coe v0 of
      C_depths_328 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.pastO
d_pastO_330 :: T_Depths_294 -> T_Owner_46 -> Integer
d_pastO_330 v0 v1
  = case coe v1 of
      C_o'45'start_48 -> coe d_past'8320'_318 (coe v0)
      C_o'45'entry_50 v2 -> coe d_past_316 v0 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.chk
d_chk_338 ::
  T_Depths_294 ->
  T_Owner_46 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_chk_338 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
      (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe d_bnd_312 v0 v2))
      (coe
         d__'8801''7495''7484'__52 (coe v1) (coe C_o'45'entry_50 (coe v2)))
-- Once.CCC.Codegen.StackDepth.cost-k
d_cost'45'k_346 ::
  T_Depths_294 -> T_Owner_46 -> T_Kind_70 -> Integer
d_cost'45'k_346 v0 v1 v2
  = case coe v2 of
      C_k'45'call_72 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_chk_338 (coe v0) (coe v1) (coe v3)) (coe (0 :: Integer))
             (coe addInt (coe (1 :: Integer)) (coe d_dep_314 v0 v3))
      C_k'45'clo_74
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_clo'45'chk_320 v0 v1) (coe (0 :: Integer))
             (coe addInt (coe (1 :: Integer)) (coe d_clo'45'dep_322 (coe v0)))
      C_k'45'sig_76 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_sig'45'chk_324 (coe v0)) (coe (0 :: Integer)) (coe v3)
      C_k'45'entry_78 v3 v4 -> coe (0 :: Integer)
      C_k'45'label_80 v3 -> coe (0 :: Integer)
      C_k'45'jump_82 v3 -> coe (0 :: Integer)
      C_k'45'branch_84 v3 -> coe (0 :: Integer)
      C_k'45'ret_86 -> coe (0 :: Integer)
      C_k'45'start_88 v3 -> coe (0 :: Integer)
      C_k'45'none_90 -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.cost
d_cost_392 ::
  T_Depths_294 ->
  T_Owner_46 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  Integer
d_cost_392 v0 v1 v2
  = coe d_cost'45'k_346 (coe v0) (coe v1) (coe d_kind_120 (coe v2))
-- Once.CCC.Codegen.StackDepth.thunk-ok
d_thunk'45'ok_400 ::
  T_Depths_294 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_thunk'45'ok_400 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v2
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
             (coe d_dep_314 v0 v1) (coe d_clo'45'dep_322 (coe v0))
      MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.extra-k
d_extra'45'k_408 :: T_Depths_294 -> T_Owner_46 -> T_Kind_70 -> Bool
d_extra'45'k_408 v0 v1 v2
  = case coe v2 of
      C_k'45'call_72 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_k'45'clo_74 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_k'45'sig_76 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_k'45'entry_78 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                (coe addInt (coe d_past_316 v0 v3) (coe v4)) (coe d_dep_314 v0 v3))
             (coe d_thunk'45'ok_400 (coe v0) (coe v3))
      C_k'45'label_80 v3
        -> coe d__'8801''7495''7484'__52 (coe d_lown_326 v0 v3) (coe v1)
      C_k'45'jump_82 v3
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
             (coe d_pastO_330 (coe v0) (coe d_lown_326 v0 v3))
             (coe d_pastO_330 (coe v0) (coe v1))
      C_k'45'branch_84 v3
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
             (coe d_pastO_330 (coe v0) (coe d_lown_326 v0 v3))
             (coe d_pastO_330 (coe v0) (coe v1))
      C_k'45'ret_86 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_k'45'start_88 v3
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
             (coe d_pastO_330 (coe v0) (coe v1)) (coe v3)
      C_k'45'none_90 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.ok-at
d_ok'45'at_462 ::
  T_Depths_294 ->
  T_Owner_46 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 -> Bool
d_ok'45'at_462 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
         (coe d_cost_392 (coe v0) (coe v1) (coe v2))
         (coe d_pastO_330 (coe v0) (coe v1)))
      (coe d_extra'45'k_408 (coe v0) (coe v1) (coe d_kind_120 (coe v2)))
-- Once.CCC.Codegen.StackDepth.fall-ok
d_fall'45'ok_470 ::
  T_Depths_294 -> T_Owner_46 -> Bool -> T_Owner_46 -> Bool
d_fall'45'ok_470 v0 v1 v2 v3
  = if coe v2
      then coe
             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
             (coe d_pastO_330 (coe v0) (coe v3))
             (coe d_pastO_330 (coe v0) (coe v1))
      else coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
-- Once.CCC.Codegen.StackDepth.consistent-from
d_consistent'45'from_484 ::
  T_Depths_294 ->
  T_Owner_46 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] -> Bool
d_consistent'45'from_484 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                d_ok'45'at_462 (coe v0) (coe d_own_150 (coe v1) (coe v4)) (coe v4))
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   d_fall'45'ok_470 (coe v0) (coe v1) (coe v2)
                   (coe d_own_150 (coe v1) (coe v4)))
                (coe
                   d_consistent'45'from_484 (coe v0) (coe d_own_150 (coe v1) (coe v4))
                   (coe d_falls'45'k_176 (coe d_kind_120 (coe v4))) (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.consistent?
d_consistent'63'_502 ::
  T_Depths_294 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] -> Bool
d_consistent'63'_502 v0 v1
  = coe
      d_consistent'45'from_484 (coe v0) (coe C_o'45'start_48)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v1)
-- Once.CCC.Codegen.StackDepth.jumps-k
d_jumps'45'k_508 ::
  T_Kind_70 -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> ()
d_jumps'45'k_508 = erased
-- Once.CCC.Codegen.StackDepth.jumps-to
d_jumps'45'to_520 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> ()
d_jumps'45'to_520 = erased
-- Once.CCC.Codegen.StackDepth.jumps-not-entry
d_jumps'45'not'45'entry_532 ::
  T_Kind_70 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jumps'45'not'45'entry_532 = erased
-- Once.CCC.Codegen.StackDepth.Cert
d_Cert_542 a0 a1 = ()
data T_Cert_542
  = C_constructor_640 (Integer ->
                       MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Data.Nat.Base.T__'8804'__22)
                      (Integer ->
                       MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
                       Integer ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Data.Nat.Base.T__'8804'__22)
                      (Integer ->
                       MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
                       Integer ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Data.Nat.Base.T__'8804'__22)
                      (Integer ->
                       Integer ->
                       MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
                       AgdaAny ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Data.Nat.Base.T__'8804'__22)
                      (Integer ->
                       Integer ->
                       Integer ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Data.Nat.Base.T__'8804'__22)
                      (Integer ->
                       MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
                       MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Data.Nat.Base.T__'8804'__22)
-- Once.CCC.Codegen.StackDepth.Cert.cost-le
d_cost'45'le_598 ::
  T_Cert_542 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_cost'45'le_598 v0
  = case coe v0 of
      C_constructor_640 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Cert.dep-le
d_dep'45'le_606 ::
  T_Cert_542 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_dep'45'le_606 v0
  = case coe v0 of
      C_constructor_640 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Cert.clo-le
d_clo'45'le_614 ::
  T_Cert_542 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_clo'45'le_614 v0
  = case coe v0 of
      C_constructor_640 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Cert.jump-le
d_jump'45'le_622 ::
  T_Cert_542 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_jump'45'le_622 v0
  = case coe v0 of
      C_constructor_640 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Cert.start-le
d_start'45'le_630 ::
  T_Cert_542 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_start'45'le_630 v0
  = case coe v0 of
      C_constructor_640 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Cert.fall-le
d_fall'45'le_638 ::
  T_Cert_542 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_fall'45'le_638 v0
  = case coe v0 of
      C_constructor_640 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.∧-l
d_'8743''45'l_646 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'l_646 = erased
-- Once.CCC.Codegen.StackDepth.∧-r
d_'8743''45'r_652 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'r_652 = erased
-- Once.CCC.Codegen.StackDepth.≤ᵇ-sound
d_'8804''7495''45'sound_660 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_'8804''7495''45'sound_660 v0 ~v1 ~v2
  = du_'8804''7495''45'sound_660 v0
du_'8804''7495''45'sound_660 ::
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_'8804''7495''45'sound_660 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''7495''8658''8804'_2854
      (coe v0)
-- Once.CCC.Codegen.StackDepth.rest-of
d_rest'45'of_678 ::
  T_Depths_294 ->
  T_Owner_46 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rest'45'of_678 = erased
-- Once.CCC.Codegen.StackDepth.ok-of
d_ok'45'of_704 ::
  T_Depths_294 ->
  T_Owner_46 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ok'45'of_704 = erased
-- Once.CCC.Codegen.StackDepth.fall-of
d_fall'45'of_752 ::
  T_Depths_294 ->
  T_Owner_46 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_fall'45'of_752 v0 v1 ~v2 v3 ~v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10
  = du_fall'45'of_752 v0 v1 v3 v5
du_fall'45'of_752 ::
  T_Depths_294 ->
  T_Owner_46 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_fall'45'of_752 v0 v1 v2 v3
  = case coe v2 of
      (:) v4 v5
        -> case coe v3 of
             0 -> coe
                    seq (coe v5)
                    (coe
                       du_'8804''7495''45'sound_660
                       (coe
                          d_pastO_330 (coe v0)
                          (coe d_owner'45'from_200 (coe v1) (coe v2) (coe (1 :: Integer)))))
             _ -> let v6 = subInt (coe v3) (coe (1 :: Integer)) in
                  coe
                    (coe
                       du_fall'45'of_752 (coe v0) (coe d_own_150 (coe v1) (coe v4))
                       (coe v5) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.extra-of
d_extra'45'of_806 ::
  T_Depths_294 ->
  T_Owner_46 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_extra'45'of_806 = erased
-- Once.CCC.Codegen.StackDepth.label-owner
d_label'45'owner_858 ::
  T_Depths_294 ->
  T_Owner_46 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_label'45'owner_858 = erased
-- Once.CCC.Codegen.StackDepth.jump-k
d_jump'45'k_876 ::
  T_Depths_294 ->
  T_Owner_46 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  T_Kind_70 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_jump'45'k_876 v0 ~v1 v2 v3 ~v4 ~v5 = du_jump'45'k_876 v0 v2 v3
du_jump'45'k_876 ::
  T_Depths_294 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  T_Kind_70 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_jump'45'k_876 v0 v1 v2
  = coe
      seq (coe v2)
      (coe
         du_'8804''7495''45'sound_660
         (coe d_pastO_330 (coe v0) (coe d_lown_326 v0 v1)))
-- Once.CCC.Codegen.StackDepth.jump-at
d_jump'45'at_910 ::
  T_Depths_294 ->
  T_Owner_46 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_jump'45'at_910 v0 ~v1 ~v2 v3 v4 v5 ~v6 ~v7
  = du_jump'45'at_910 v0 v3 v4 v5
du_jump'45'at_910 ::
  T_Depths_294 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_jump'45'at_910 v0 v1 v2 v3
  = coe du_go_934 (coe v0) (coe v3) (coe d_at_220 (coe v1) (coe v2))
-- Once.CCC.Codegen.StackDepth._.go
d_go_934 ::
  T_Depths_294 ->
  T_Owner_46 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_go_934 v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 v8 ~v9 ~v10
  = du_go_934 v0 v5 v8
du_go_934 ::
  T_Depths_294 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_go_934 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe du_jump'45'k_876 (coe v0) (coe v1) (coe d_kind_120 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.entry-ok
d_entry'45'ok_950 ::
  T_Depths_294 ->
  T_Owner_46 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_entry'45'ok_950 ~v0 ~v1 ~v2 ~v3 ~v4 = du_entry'45'ok_950
du_entry'45'ok_950 :: MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_entry'45'ok_950
  = coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased
-- Once.CCC.Codegen.StackDepth.cert-of
d_cert'45'of_966 ::
  T_Depths_294 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Cert_542
d_cert'45'of_966 v0 v1 ~v2 = du_cert'45'of_966 v0 v1
du_cert'45'of_966 ::
  T_Depths_294 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  T_Cert_542
du_cert'45'of_966 v0 v1
  = coe
      C_constructor_640
      (coe
         (\ v2 v3 v4 ->
            coe
              du_'8804''7495''45'sound_660
              (coe d_cost_392 (coe v0) (coe d_owner_218 v1 v2) (coe v3))))
      (coe
         (\ v2 v3 v4 v5 ->
            coe
              du_'8804''7495''45'sound_660
              (coe addInt (coe d_past_316 v0 v3) (coe v4))))
      (coe
         (\ v2 v3 v4 v5 ->
            coe
              du_'8804''7495''45'sound_660
              (coe
                 d_dep_314 v0
                 (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v3)))))
      (coe
         (\ v2 v3 v4 v5 v6 ->
            coe du_jump'45'at_910 (coe v0) (coe v1) (coe v2) (coe v4)))
      (coe
         (\ v2 v3 v4 v5 ->
            coe
              du_'8804''7495''45'sound_660
              (coe d_pastO_330 (coe v0) (coe d_owner_218 v1 v2))))
      (\ v2 v3 v4 v5 v6 v7 ->
         coe du_fall'45'of_752 (coe v0) (coe C_o'45'start_48) (coe v1) v2)
-- Once.CCC.Codegen.StackDepth._.cs
d_cs_978 ::
  T_Depths_294 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cs_978 = erased
-- Once.CCC.Codegen.StackDepth.T₀
d_T'8320'_1034 :: Integer -> T_Depths_294
d_T'8320'_1034 v0
  = coe
      C_depths_328
      (coe (\ v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
      (coe (\ v1 -> v0)) (coe (\ v1 -> 0 :: Integer))
      (coe (0 :: Integer))
      (coe (\ v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
      (coe v0) (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
      (coe (\ v1 -> coe C_o'45'start_48))
-- Once.CCC.Codegen.StackDepth.cost₀-k
d_cost'8320''45'k_1054 ::
  Integer ->
  T_Owner_46 ->
  T_Kind_70 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cost'8320''45'k_1054 = erased
-- Once.CCC.Codegen.StackDepth.pastO₀
d_pastO'8320'_1104 ::
  Integer ->
  T_Owner_46 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pastO'8320'_1104 = erased
-- Once.CCC.Codegen.StackDepth.cert₀
d_cert'8320'_1120 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  T_Cert_542
d_cert'8320'_1120 v0 ~v1 v2 = du_cert'8320'_1120 v0 v2
du_cert'8320'_1120 ::
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  T_Cert_542
du_cert'8320'_1120 v0 v1
  = coe
      C_constructor_640
      (coe (\ v2 v3 v4 -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
      (coe (\ v2 v3 v4 v5 -> coe v1 v2 v3 v4 v5))
      (coe
         (\ v2 v3 v4 v5 ->
            MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
              (coe
                 d_dep_314 (d_T'8320'_1034 (coe v0))
                 (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v3)))))
      (coe
         (\ v2 v3 v4 v5 v6 -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
      (coe
         (\ v2 v3 v4 v5 -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
      (coe
         (\ v2 v3 v4 v5 v6 v7 ->
            coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
