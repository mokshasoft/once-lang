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
-- Once.CCC.Codegen.StackDepth.sigop-scratch
d_sigop'45'scratch_24 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Integer
d_sigop'45'scratch_24 ~v0 ~v1 v2 = du_sigop'45'scratch_24 v2
du_sigop'45'scratch_24 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Integer
du_sigop'45'scratch_24 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v2 v3 v4
           -> coe du_block'45'scratch_12 (coe v3) (coe v4)
         _ -> coe v1)
-- Once.CCC.Codegen.StackDepth.sigop-need
d_sigop'45'need_32 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Integer
d_sigop'45'need_32 ~v0 ~v1 v2 = du_sigop'45'need_32 v2
du_sigop'45'need_32 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Integer
du_sigop'45'need_32 v0
  = coe
      addInt
      (coe
         du_sigop'45'scratch_24
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v0)))
      (coe d_sigop'45'call'45'words_18)
-- Once.CCC.Codegen.StackDepth.Owner
d_Owner_36 = ()
data T_Owner_36
  = C_o'45'start_38 |
    C_o'45'entry_40 MAlonzo.Code.Once.CCC.Label.T_EntryId_22
-- Once.CCC.Codegen.StackDepth._≡ᵇᴼ_
d__'8801''7495''7484'__42 :: T_Owner_36 -> T_Owner_36 -> Bool
d__'8801''7495''7484'__42 v0 v1
  = case coe v0 of
      C_o'45'start_38
        -> case coe v1 of
             C_o'45'start_38 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             C_o'45'entry_40 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      C_o'45'entry_40 v2
        -> case coe v1 of
             C_o'45'start_38 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             C_o'45'entry_40 v3
               -> coe
                    MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7473'__136 (coe v2)
                    (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.≡ᵇᴼ-true
d_'8801''7495''7484''45'true_52 ::
  T_Owner_36 ->
  T_Owner_36 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''7484''45'true_52 = erased
-- Once.CCC.Codegen.StackDepth.Kind
d_Kind_60 = ()
data T_Kind_60
  = C_k'45'call_62 MAlonzo.Code.Once.CCC.Label.T_EntryId_22 |
    C_k'45'clo_64 | C_k'45'sig_66 Integer |
    C_k'45'entry_68 MAlonzo.Code.Once.CCC.Label.T_EntryId_22 Integer |
    C_k'45'label_70 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_k'45'jump_72 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_k'45'branch_74 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_k'45'ret_76 | C_k'45'start_78 Integer | C_k'45'none_80
-- Once.CCC.Codegen.StackDepth.kindC
d_kindC_82 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_2768 -> T_Kind_60
d_kindC_82 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_2770 v1
        -> coe C_k'45'label_70 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_2772 v1
        -> coe C_k'45'jump_72 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_2774 v1
        -> coe C_k'45'branch_74 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_2776 v1 v2 v3
        -> coe C_k'45'branch_74 (coe v3)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_2778 v1 v2
        -> coe C_k'45'entry_68 (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_2780 v1
        -> coe C_k'45'ret_76
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_2782 v1
        -> coe
             C_k'45'call_62
             (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_2784 v1 v2
        -> coe C_k'45'start_78 (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_2786
        -> coe C_k'45'ret_76
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.kind-plain
d_kind'45'plain_100 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  T_Kind_60
d_kind'45'plain_100 v0
  = let v1 = coe C_k'45'none_80 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_2856
           -> coe C_k'45'clo_64
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_2862 v2 v3 v4
           -> coe C_k'45'sig_66 (coe du_sigop'45'need_32 (coe v4))
         _ -> coe v1)
-- Once.CCC.Codegen.StackDepth.kind-at
d_kind'45'at_104 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_2768 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  T_Kind_60
d_kind'45'at_104 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe d_kindC_82 (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe d_kind'45'plain_100 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.kind
d_kind_110 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  T_Kind_60
d_kind_110 v0
  = coe
      d_kind'45'at_104
      (coe
         MAlonzo.Code.Once.CCC.Machine.Footprint.d_ctrl'45'of_16 (coe v0))
      (coe v0)
-- Once.CCC.Codegen.StackDepth.own-k
d_own'45'k_114 :: T_Owner_36 -> T_Kind_60 -> T_Owner_36
d_own'45'k_114 v0 v1
  = case coe v1 of
      C_k'45'call_62 v2 -> coe v0
      C_k'45'clo_64 -> coe v0
      C_k'45'sig_66 v2 -> coe v0
      C_k'45'entry_68 v2 v3 -> coe C_o'45'entry_40 (coe v2)
      C_k'45'label_70 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7477'__58 (coe v2)
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_skip'45'label_188))
             (coe C_o'45'start_38) (coe v0)
      C_k'45'jump_72 v2 -> coe v0
      C_k'45'branch_74 v2 -> coe v0
      C_k'45'ret_76 -> coe v0
      C_k'45'start_78 v2 -> coe v0
      C_k'45'none_80 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.own
d_own_140 ::
  T_Owner_36 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  T_Owner_36
d_own_140 v0 v1
  = coe d_own'45'k_114 (coe v0) (coe d_kind_110 (coe v1))
-- Once.CCC.Codegen.StackDepth.entry-k
d_entry'45'k_146 :: T_Kind_60 -> Bool
d_entry'45'k_146 v0
  = case coe v0 of
      C_k'45'call_62 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'clo_64 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'sig_66 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'entry_68 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_k'45'label_70 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'jump_72 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'branch_74 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'ret_76 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'start_78 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'none_80 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.entry-plain
d_entry'45'plain_150 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_entry'45'plain_150 = erased
-- Once.CCC.Codegen.StackDepth.entry-other
d_entry'45'other_154 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_entry'45'other_154 = erased
-- Once.CCC.Codegen.StackDepth.frame-k
d_frame'45'k_162 :: T_Kind_60 -> Integer
d_frame'45'k_162 v0
  = case coe v0 of
      C_k'45'call_62 v1 -> coe (0 :: Integer)
      C_k'45'clo_64 -> coe (0 :: Integer)
      C_k'45'sig_66 v1 -> coe (0 :: Integer)
      C_k'45'entry_68 v1 v2 -> coe v2
      C_k'45'label_70 v1 -> coe (0 :: Integer)
      C_k'45'jump_72 v1 -> coe (0 :: Integer)
      C_k'45'branch_74 v1 -> coe (0 :: Integer)
      C_k'45'ret_76 -> coe (0 :: Integer)
      C_k'45'start_78 v1 -> coe (0 :: Integer)
      C_k'45'none_80 -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.falls-k
d_falls'45'k_166 :: T_Kind_60 -> Bool
d_falls'45'k_166 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v0 of
         C_k'45'jump_72 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
         C_k'45'ret_76 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
         _ -> coe v1)
-- Once.CCC.Codegen.StackDepth.frame-other
d_frame'45'other_170 ::
  T_Kind_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_frame'45'other_170 = erased
-- Once.CCC.Codegen.StackDepth.before-from
d_before'45'from_172 ::
  T_Owner_36 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  Integer -> T_Owner_36
d_before'45'from_172 v0 v1 v2
  = case coe v1 of
      [] -> coe v0
      (:) v3 v4
        -> case coe v2 of
             0 -> coe v0
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe
                    (coe
                       d_before'45'from_172 (coe d_own_140 (coe v0) (coe v3)) (coe v4)
                       (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.owner-from
d_owner'45'from_190 ::
  T_Owner_36 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  Integer -> T_Owner_36
d_owner'45'from_190 v0 v1 v2
  = case coe v1 of
      [] -> coe v0
      (:) v3 v4
        -> case coe v2 of
             0 -> coe d_own_140 (coe v0) (coe v3)
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe
                    (coe
                       d_owner'45'from_190 (coe d_own_140 (coe v0) (coe v3)) (coe v4)
                       (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.owner
d_owner_208 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  Integer -> T_Owner_36
d_owner_208 = coe d_owner'45'from_190 (coe C_o'45'start_38)
-- Once.CCC.Codegen.StackDepth.at
d_at_210 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850
d_at_210 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe d_at_210 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.owner-from-suc
d_owner'45'from'45'suc_226 ::
  T_Owner_36 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_owner'45'from'45'suc_226 = erased
-- Once.CCC.Codegen.StackDepth.owner-from-end
d_owner'45'from'45'end_256 ::
  T_Owner_36 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_owner'45'from'45'end_256 = erased
-- Once.CCC.Codegen.StackDepth.Depths
d_Depths_284 = ()
data T_Depths_284
  = C_depths_318 (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool)
                 (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer)
                 (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer) Integer
                 (T_Owner_36 -> Bool) Integer Bool
                 (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> T_Owner_36)
-- Once.CCC.Codegen.StackDepth.Depths.bnd
d_bnd_302 ::
  T_Depths_284 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_bnd_302 v0
  = case coe v0 of
      C_depths_318 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.dep
d_dep_304 ::
  T_Depths_284 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer
d_dep_304 v0
  = case coe v0 of
      C_depths_318 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.past
d_past_306 ::
  T_Depths_284 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer
d_past_306 v0
  = case coe v0 of
      C_depths_318 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.past₀
d_past'8320'_308 :: T_Depths_284 -> Integer
d_past'8320'_308 v0
  = case coe v0 of
      C_depths_318 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.clo-chk
d_clo'45'chk_310 :: T_Depths_284 -> T_Owner_36 -> Bool
d_clo'45'chk_310 v0
  = case coe v0 of
      C_depths_318 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.clo-dep
d_clo'45'dep_312 :: T_Depths_284 -> Integer
d_clo'45'dep_312 v0
  = case coe v0 of
      C_depths_318 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.sig-chk
d_sig'45'chk_314 :: T_Depths_284 -> Bool
d_sig'45'chk_314 v0
  = case coe v0 of
      C_depths_318 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.lown
d_lown_316 ::
  T_Depths_284 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> T_Owner_36
d_lown_316 v0
  = case coe v0 of
      C_depths_318 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.pastO
d_pastO_320 :: T_Depths_284 -> T_Owner_36 -> Integer
d_pastO_320 v0 v1
  = case coe v1 of
      C_o'45'start_38 -> coe d_past'8320'_308 (coe v0)
      C_o'45'entry_40 v2 -> coe d_past_306 v0 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.chk
d_chk_328 ::
  T_Depths_284 ->
  T_Owner_36 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_chk_328 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
      (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe d_bnd_302 v0 v2))
      (coe
         d__'8801''7495''7484'__42 (coe v1) (coe C_o'45'entry_40 (coe v2)))
-- Once.CCC.Codegen.StackDepth.cost-k
d_cost'45'k_336 ::
  T_Depths_284 -> T_Owner_36 -> T_Kind_60 -> Integer
d_cost'45'k_336 v0 v1 v2
  = case coe v2 of
      C_k'45'call_62 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_chk_328 (coe v0) (coe v1) (coe v3)) (coe (0 :: Integer))
             (coe addInt (coe (1 :: Integer)) (coe d_dep_304 v0 v3))
      C_k'45'clo_64
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_clo'45'chk_310 v0 v1) (coe (0 :: Integer))
             (coe addInt (coe (1 :: Integer)) (coe d_clo'45'dep_312 (coe v0)))
      C_k'45'sig_66 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_sig'45'chk_314 (coe v0)) (coe (0 :: Integer)) (coe v3)
      C_k'45'entry_68 v3 v4 -> coe (0 :: Integer)
      C_k'45'label_70 v3 -> coe (0 :: Integer)
      C_k'45'jump_72 v3 -> coe (0 :: Integer)
      C_k'45'branch_74 v3 -> coe (0 :: Integer)
      C_k'45'ret_76 -> coe (0 :: Integer)
      C_k'45'start_78 v3 -> coe (0 :: Integer)
      C_k'45'none_80 -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.cost
d_cost_382 ::
  T_Depths_284 ->
  T_Owner_36 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  Integer
d_cost_382 v0 v1 v2
  = coe d_cost'45'k_336 (coe v0) (coe v1) (coe d_kind_110 (coe v2))
-- Once.CCC.Codegen.StackDepth.thunk-ok
d_thunk'45'ok_390 ::
  T_Depths_284 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_thunk'45'ok_390 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v2
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
             (coe d_dep_304 v0 v1) (coe d_clo'45'dep_312 (coe v0))
      MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.extra-k
d_extra'45'k_398 :: T_Depths_284 -> T_Owner_36 -> T_Kind_60 -> Bool
d_extra'45'k_398 v0 v1 v2
  = case coe v2 of
      C_k'45'call_62 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_k'45'clo_64 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_k'45'sig_66 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_k'45'entry_68 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                (coe addInt (coe d_past_306 v0 v3) (coe v4)) (coe d_dep_304 v0 v3))
             (coe d_thunk'45'ok_390 (coe v0) (coe v3))
      C_k'45'label_70 v3
        -> coe d__'8801''7495''7484'__42 (coe d_lown_316 v0 v3) (coe v1)
      C_k'45'jump_72 v3
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
             (coe d_pastO_320 (coe v0) (coe d_lown_316 v0 v3))
             (coe d_pastO_320 (coe v0) (coe v1))
      C_k'45'branch_74 v3
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
             (coe d_pastO_320 (coe v0) (coe d_lown_316 v0 v3))
             (coe d_pastO_320 (coe v0) (coe v1))
      C_k'45'ret_76 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_k'45'start_78 v3
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
             (coe d_pastO_320 (coe v0) (coe v1)) (coe v3)
      C_k'45'none_80 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.ok-at
d_ok'45'at_452 ::
  T_Depths_284 ->
  T_Owner_36 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 -> Bool
d_ok'45'at_452 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
         (coe d_cost_382 (coe v0) (coe v1) (coe v2))
         (coe d_pastO_320 (coe v0) (coe v1)))
      (coe d_extra'45'k_398 (coe v0) (coe v1) (coe d_kind_110 (coe v2)))
-- Once.CCC.Codegen.StackDepth.fall-ok
d_fall'45'ok_460 ::
  T_Depths_284 -> T_Owner_36 -> Bool -> T_Owner_36 -> Bool
d_fall'45'ok_460 v0 v1 v2 v3
  = if coe v2
      then coe
             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
             (coe d_pastO_320 (coe v0) (coe v3))
             (coe d_pastO_320 (coe v0) (coe v1))
      else coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
-- Once.CCC.Codegen.StackDepth.consistent-from
d_consistent'45'from_474 ::
  T_Depths_284 ->
  T_Owner_36 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] -> Bool
d_consistent'45'from_474 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                d_ok'45'at_452 (coe v0) (coe d_own_140 (coe v1) (coe v4)) (coe v4))
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   d_fall'45'ok_460 (coe v0) (coe v1) (coe v2)
                   (coe d_own_140 (coe v1) (coe v4)))
                (coe
                   d_consistent'45'from_474 (coe v0) (coe d_own_140 (coe v1) (coe v4))
                   (coe d_falls'45'k_166 (coe d_kind_110 (coe v4))) (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.consistent?
d_consistent'63'_492 ::
  T_Depths_284 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] -> Bool
d_consistent'63'_492 v0 v1
  = coe
      d_consistent'45'from_474 (coe v0) (coe C_o'45'start_38)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v1)
-- Once.CCC.Codegen.StackDepth.jumps-k
d_jumps'45'k_498 ::
  T_Kind_60 -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> ()
d_jumps'45'k_498 = erased
-- Once.CCC.Codegen.StackDepth.jumps-to
d_jumps'45'to_510 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> ()
d_jumps'45'to_510 = erased
-- Once.CCC.Codegen.StackDepth.jumps-not-entry
d_jumps'45'not'45'entry_522 ::
  T_Kind_60 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jumps'45'not'45'entry_522 = erased
-- Once.CCC.Codegen.StackDepth.Cert
d_Cert_532 a0 a1 = ()
data T_Cert_532
  = C_constructor_630 (Integer ->
                       MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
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
                       MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
                       MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Data.Nat.Base.T__'8804'__22)
-- Once.CCC.Codegen.StackDepth.Cert.cost-le
d_cost'45'le_588 ::
  T_Cert_532 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_cost'45'le_588 v0
  = case coe v0 of
      C_constructor_630 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Cert.dep-le
d_dep'45'le_596 ::
  T_Cert_532 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_dep'45'le_596 v0
  = case coe v0 of
      C_constructor_630 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Cert.clo-le
d_clo'45'le_604 ::
  T_Cert_532 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_clo'45'le_604 v0
  = case coe v0 of
      C_constructor_630 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Cert.jump-le
d_jump'45'le_612 ::
  T_Cert_532 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_jump'45'le_612 v0
  = case coe v0 of
      C_constructor_630 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Cert.start-le
d_start'45'le_620 ::
  T_Cert_532 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_start'45'le_620 v0
  = case coe v0 of
      C_constructor_630 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Cert.fall-le
d_fall'45'le_628 ::
  T_Cert_532 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_fall'45'le_628 v0
  = case coe v0 of
      C_constructor_630 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.∧-l
d_'8743''45'l_636 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'l_636 = erased
-- Once.CCC.Codegen.StackDepth.∧-r
d_'8743''45'r_642 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'r_642 = erased
-- Once.CCC.Codegen.StackDepth.≤ᵇ-sound
d_'8804''7495''45'sound_650 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_'8804''7495''45'sound_650 v0 ~v1 ~v2
  = du_'8804''7495''45'sound_650 v0
du_'8804''7495''45'sound_650 ::
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_'8804''7495''45'sound_650 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''7495''8658''8804'_2854
      (coe v0)
-- Once.CCC.Codegen.StackDepth.rest-of
d_rest'45'of_668 ::
  T_Depths_284 ->
  T_Owner_36 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rest'45'of_668 = erased
-- Once.CCC.Codegen.StackDepth.ok-of
d_ok'45'of_694 ::
  T_Depths_284 ->
  T_Owner_36 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ok'45'of_694 = erased
-- Once.CCC.Codegen.StackDepth.fall-of
d_fall'45'of_742 ::
  T_Depths_284 ->
  T_Owner_36 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_fall'45'of_742 v0 v1 ~v2 v3 ~v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10
  = du_fall'45'of_742 v0 v1 v3 v5
du_fall'45'of_742 ::
  T_Depths_284 ->
  T_Owner_36 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_fall'45'of_742 v0 v1 v2 v3
  = case coe v2 of
      (:) v4 v5
        -> case coe v3 of
             0 -> coe
                    seq (coe v5)
                    (coe
                       du_'8804''7495''45'sound_650
                       (coe
                          d_pastO_320 (coe v0)
                          (coe d_owner'45'from_190 (coe v1) (coe v2) (coe (1 :: Integer)))))
             _ -> let v6 = subInt (coe v3) (coe (1 :: Integer)) in
                  coe
                    (coe
                       du_fall'45'of_742 (coe v0) (coe d_own_140 (coe v1) (coe v4))
                       (coe v5) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.extra-of
d_extra'45'of_796 ::
  T_Depths_284 ->
  T_Owner_36 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_extra'45'of_796 = erased
-- Once.CCC.Codegen.StackDepth.label-owner
d_label'45'owner_848 ::
  T_Depths_284 ->
  T_Owner_36 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_label'45'owner_848 = erased
-- Once.CCC.Codegen.StackDepth.jump-k
d_jump'45'k_866 ::
  T_Depths_284 ->
  T_Owner_36 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  T_Kind_60 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_jump'45'k_866 v0 ~v1 v2 v3 ~v4 ~v5 = du_jump'45'k_866 v0 v2 v3
du_jump'45'k_866 ::
  T_Depths_284 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  T_Kind_60 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_jump'45'k_866 v0 v1 v2
  = coe
      seq (coe v2)
      (coe
         du_'8804''7495''45'sound_650
         (coe d_pastO_320 (coe v0) (coe d_lown_316 v0 v1)))
-- Once.CCC.Codegen.StackDepth.jump-at
d_jump'45'at_900 ::
  T_Depths_284 ->
  T_Owner_36 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_jump'45'at_900 v0 ~v1 ~v2 v3 v4 v5 ~v6 ~v7
  = du_jump'45'at_900 v0 v3 v4 v5
du_jump'45'at_900 ::
  T_Depths_284 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_jump'45'at_900 v0 v1 v2 v3
  = coe du_go_924 (coe v0) (coe v3) (coe d_at_210 (coe v1) (coe v2))
-- Once.CCC.Codegen.StackDepth._.go
d_go_924 ::
  T_Depths_284 ->
  T_Owner_36 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_go_924 v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 v8 ~v9 ~v10
  = du_go_924 v0 v5 v8
du_go_924 ::
  T_Depths_284 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_go_924 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe du_jump'45'k_866 (coe v0) (coe v1) (coe d_kind_110 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.entry-ok
d_entry'45'ok_940 ::
  T_Depths_284 ->
  T_Owner_36 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_entry'45'ok_940 ~v0 ~v1 ~v2 ~v3 ~v4 = du_entry'45'ok_940
du_entry'45'ok_940 :: MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_entry'45'ok_940
  = coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased
-- Once.CCC.Codegen.StackDepth.cert-of
d_cert'45'of_956 ::
  T_Depths_284 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Cert_532
d_cert'45'of_956 v0 v1 ~v2 = du_cert'45'of_956 v0 v1
du_cert'45'of_956 ::
  T_Depths_284 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  T_Cert_532
du_cert'45'of_956 v0 v1
  = coe
      C_constructor_630
      (coe
         (\ v2 v3 v4 ->
            coe
              du_'8804''7495''45'sound_650
              (coe d_cost_382 (coe v0) (coe d_owner_208 v1 v2) (coe v3))))
      (coe
         (\ v2 v3 v4 v5 ->
            coe
              du_'8804''7495''45'sound_650
              (coe addInt (coe d_past_306 v0 v3) (coe v4))))
      (coe
         (\ v2 v3 v4 v5 ->
            coe
              du_'8804''7495''45'sound_650
              (coe
                 d_dep_304 v0
                 (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v3)))))
      (coe
         (\ v2 v3 v4 v5 v6 ->
            coe du_jump'45'at_900 (coe v0) (coe v1) (coe v2) (coe v4)))
      (coe
         (\ v2 v3 v4 v5 ->
            coe
              du_'8804''7495''45'sound_650
              (coe d_pastO_320 (coe v0) (coe d_owner_208 v1 v2))))
      (\ v2 v3 v4 v5 v6 v7 ->
         coe du_fall'45'of_742 (coe v0) (coe C_o'45'start_38) (coe v1) v2)
-- Once.CCC.Codegen.StackDepth._.cs
d_cs_968 ::
  T_Depths_284 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cs_968 = erased
-- Once.CCC.Codegen.StackDepth.T₀
d_T'8320'_1024 :: Integer -> T_Depths_284
d_T'8320'_1024 v0
  = coe
      C_depths_318
      (coe (\ v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
      (coe (\ v1 -> v0)) (coe (\ v1 -> 0 :: Integer))
      (coe (0 :: Integer))
      (coe (\ v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
      (coe v0) (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
      (coe (\ v1 -> coe C_o'45'start_38))
-- Once.CCC.Codegen.StackDepth.cost₀-k
d_cost'8320''45'k_1044 ::
  Integer ->
  T_Owner_36 ->
  T_Kind_60 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cost'8320''45'k_1044 = erased
-- Once.CCC.Codegen.StackDepth.pastO₀
d_pastO'8320'_1094 ::
  Integer ->
  T_Owner_36 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pastO'8320'_1094 = erased
-- Once.CCC.Codegen.StackDepth.cert₀
d_cert'8320'_1110 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2850] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  T_Cert_532
d_cert'8320'_1110 v0 ~v1 v2 = du_cert'8320'_1110 v0 v2
du_cert'8320'_1110 ::
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  T_Cert_532
du_cert'8320'_1110 v0 v1
  = coe
      C_constructor_630
      (coe (\ v2 v3 v4 -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
      (coe (\ v2 v3 v4 v5 -> coe v1 v2 v3 v4 v5))
      (coe
         (\ v2 v3 v4 v5 ->
            MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
              (coe
                 d_dep_304 (d_T'8320'_1024 (coe v0))
                 (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v3)))))
      (coe
         (\ v2 v3 v4 v5 v6 -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
      (coe
         (\ v2 v3 v4 v5 -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
      (coe
         (\ v2 v3 v4 v5 v6 v7 ->
            coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
