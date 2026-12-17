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
import qualified MAlonzo.Code.Once.Spec.Name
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
-- Once.CCC.Codegen.StackDepth.Need
d_Need_28 = ()
data T_Need_28
  = C_n'45'own_30 Integer |
    C_n'45'ext_32 MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
-- Once.CCC.Codegen.StackDepth.owner-need
d_owner'45'need_40 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> T_Need_28
d_owner'45'need_40 ~v0 ~v1 v2 v3 v4 = du_owner'45'need_40 v2 v3 v4
du_owner'45'need_40 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> T_Need_28
du_owner'45'need_40 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3
        -> coe
             C_n'45'own_30
             (coe
                addInt (coe du_sigop'45'scratch_24 (coe v0))
                (coe d_sigop'45'call'45'words_18))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3
        -> coe C_n'45'ext_32 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.need-of
d_need'45'of_52 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> T_Need_28
d_need'45'of_52 ~v0 ~v1 v2 = du_need'45'of_52 v2
du_need'45'of_52 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> T_Need_28
du_need'45'of_52 v0
  = coe
      du_owner'45'need_40
      (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v0))
      (coe MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v0))
      (coe
         MAlonzo.Code.Once.SigOp.Info.du_sigop'45'owner_274
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v0)))
-- Once.CCC.Codegen.StackDepth.words-of
d_words'45'of_56 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  T_Need_28 -> Integer
d_words'45'of_56 v0 v1
  = case coe v1 of
      C_n'45'own_30 v2 -> coe v2
      C_n'45'ext_32 v2 -> coe v0 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.sigop-need
d_sigop'45'need_70 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Integer
d_sigop'45'need_70 ~v0 ~v1 v2 v3 = du_sigop'45'need_70 v2 v3
du_sigop'45'need_70 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Integer
du_sigop'45'need_70 v0 v1
  = coe d_words'45'of_56 (coe v0) (coe du_need'45'of_52 (coe v1))
-- Once.CCC.Codegen.StackDepth.external-need-at
d_external'45'need'45'at_86 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_External_250 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_external'45'need'45'at_86 = erased
-- Once.CCC.Codegen.StackDepth.external-need
d_external'45'need_112 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.SigOp.Info.T_External_250 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_external'45'need_112 = erased
-- Once.CCC.Codegen.StackDepth.Owner
d_Owner_118 = ()
data T_Owner_118
  = C_o'45'start_120 |
    C_o'45'entry_122 MAlonzo.Code.Once.CCC.Label.T_EntryId_22
-- Once.CCC.Codegen.StackDepth._≡ᵇᴼ_
d__'8801''7495''7484'__124 :: T_Owner_118 -> T_Owner_118 -> Bool
d__'8801''7495''7484'__124 v0 v1
  = case coe v0 of
      C_o'45'start_120
        -> case coe v1 of
             C_o'45'start_120 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             C_o'45'entry_122 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      C_o'45'entry_122 v2
        -> case coe v1 of
             C_o'45'start_120 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             C_o'45'entry_122 v3
               -> coe
                    MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7473'__136 (coe v2)
                    (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.≡ᵇᴼ-true
d_'8801''7495''7484''45'true_134 ::
  T_Owner_118 ->
  T_Owner_118 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''7484''45'true_134 = erased
-- Once.CCC.Codegen.StackDepth.Kind
d_Kind_142 = ()
data T_Kind_142
  = C_k'45'call_144 MAlonzo.Code.Once.CCC.Label.T_EntryId_22 |
    C_k'45'clo_146 | C_k'45'sig_148 T_Need_28 |
    C_k'45'entry_150 MAlonzo.Code.Once.CCC.Label.T_EntryId_22 Integer |
    C_k'45'label_152 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_k'45'jump_154 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_k'45'branch_156 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_k'45'ret_158 | C_k'45'start_160 Integer | C_k'45'none_162 |
    C_k'45'top_164
-- Once.CCC.Codegen.StackDepth.kindC
d_kindC_166 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_3606 -> T_Kind_142
d_kindC_166 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3608 v1
        -> coe C_k'45'label_152 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3610 v1
        -> coe C_k'45'jump_154 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3612 v1
        -> coe C_k'45'branch_156 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3614 v1 v2 v3
        -> coe C_k'45'branch_156 (coe v3)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3616 v1 v2
        -> coe C_k'45'entry_150 (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3618 v1
        -> coe C_k'45'ret_158
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3620 v1
        -> coe
             C_k'45'call_144
             (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3622 v1 v2
        -> coe C_k'45'start_160 (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3624
        -> coe C_k'45'ret_158
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3626 v1
        -> coe C_k'45'none_162
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3628 v1
        -> coe C_k'45'none_162
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3630 v1 v2
        -> coe C_k'45'none_162
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3632 v1
        -> coe C_k'45'none_162
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3634 v1
        -> coe C_k'45'top_164
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.kind-plain
d_kind'45'plain_184 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  T_Kind_142
d_kind'45'plain_184 v0
  = let v1 = coe C_k'45'none_162 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3704
           -> coe C_k'45'clo_146
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3710 v2 v3 v4
           -> coe C_k'45'sig_148 (coe du_need'45'of_52 (coe v4))
         _ -> coe v1)
-- Once.CCC.Codegen.StackDepth.kind-at
d_kind'45'at_188 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_3606 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  T_Kind_142
d_kind'45'at_188 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe d_kindC_166 (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe d_kind'45'plain_184 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.kind
d_kind_194 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  T_Kind_142
d_kind_194 v0
  = coe
      d_kind'45'at_188
      (coe
         MAlonzo.Code.Once.CCC.Machine.Footprint.d_ctrl'45'of_16 (coe v0))
      (coe v0)
-- Once.CCC.Codegen.StackDepth.own-k
d_own'45'k_198 :: T_Owner_118 -> T_Kind_142 -> T_Owner_118
d_own'45'k_198 v0 v1
  = case coe v1 of
      C_k'45'call_144 v2 -> coe v0
      C_k'45'clo_146 -> coe v0
      C_k'45'sig_148 v2 -> coe v0
      C_k'45'entry_150 v2 v3 -> coe C_o'45'entry_122 (coe v2)
      C_k'45'label_152 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7477'__58 (coe v2)
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_skip'45'label_216))
             (coe C_o'45'start_120) (coe v0)
      C_k'45'jump_154 v2 -> coe v0
      C_k'45'branch_156 v2 -> coe v0
      C_k'45'ret_158 -> coe v0
      C_k'45'start_160 v2 -> coe v0
      C_k'45'none_162 -> coe v0
      C_k'45'top_164 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.own
d_own_226 ::
  T_Owner_118 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  T_Owner_118
d_own_226 v0 v1
  = coe d_own'45'k_198 (coe v0) (coe d_kind_194 (coe v1))
-- Once.CCC.Codegen.StackDepth.entry-k
d_entry'45'k_232 :: T_Kind_142 -> Bool
d_entry'45'k_232 v0
  = case coe v0 of
      C_k'45'call_144 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'clo_146 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'sig_148 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'entry_150 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_k'45'label_152 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'jump_154 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'branch_156 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'ret_158 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'start_160 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'none_162 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_k'45'top_164 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.entry-plain
d_entry'45'plain_236 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_entry'45'plain_236 = erased
-- Once.CCC.Codegen.StackDepth.entry-other
d_entry'45'other_244 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_entry'45'other_244 = erased
-- Once.CCC.Codegen.StackDepth.frame-k
d_frame'45'k_252 :: T_Kind_142 -> Integer
d_frame'45'k_252 v0
  = case coe v0 of
      C_k'45'call_144 v1 -> coe (0 :: Integer)
      C_k'45'clo_146 -> coe (0 :: Integer)
      C_k'45'sig_148 v1 -> coe (0 :: Integer)
      C_k'45'entry_150 v1 v2 -> coe v2
      C_k'45'label_152 v1 -> coe (0 :: Integer)
      C_k'45'jump_154 v1 -> coe (0 :: Integer)
      C_k'45'branch_156 v1 -> coe (0 :: Integer)
      C_k'45'ret_158 -> coe (0 :: Integer)
      C_k'45'start_160 v1 -> coe (0 :: Integer)
      C_k'45'none_162 -> coe (0 :: Integer)
      C_k'45'top_164 -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.falls-k
d_falls'45'k_256 :: T_Kind_142 -> Bool
d_falls'45'k_256 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v0 of
         C_k'45'jump_154 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
         C_k'45'ret_158 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
         _ -> coe v1)
-- Once.CCC.Codegen.StackDepth.frame-other
d_frame'45'other_260 ::
  T_Kind_142 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_frame'45'other_260 = erased
-- Once.CCC.Codegen.StackDepth.before-from
d_before'45'from_262 ::
  T_Owner_118 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  Integer -> T_Owner_118
d_before'45'from_262 v0 v1 v2
  = case coe v1 of
      [] -> coe v0
      (:) v3 v4
        -> case coe v2 of
             0 -> coe v0
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe
                    (coe
                       d_before'45'from_262 (coe d_own_226 (coe v0) (coe v3)) (coe v4)
                       (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.owner-from
d_owner'45'from_280 ::
  T_Owner_118 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  Integer -> T_Owner_118
d_owner'45'from_280 v0 v1 v2
  = case coe v1 of
      [] -> coe v0
      (:) v3 v4
        -> case coe v2 of
             0 -> coe d_own_226 (coe v0) (coe v3)
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe
                    (coe
                       d_owner'45'from_280 (coe d_own_226 (coe v0) (coe v3)) (coe v4)
                       (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.owner
d_owner_298 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  Integer -> T_Owner_118
d_owner_298 = coe d_owner'45'from_280 (coe C_o'45'start_120)
-- Once.CCC.Codegen.StackDepth.at
d_at_300 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
d_at_300 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe d_at_300 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.owner-from-suc
d_owner'45'from'45'suc_316 ::
  T_Owner_118 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_owner'45'from'45'suc_316 = erased
-- Once.CCC.Codegen.StackDepth.owner-from-end
d_owner'45'from'45'end_346 ::
  T_Owner_118 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_owner'45'from'45'end_346 = erased
-- Once.CCC.Codegen.StackDepth.Depths
d_Depths_374 = ()
data T_Depths_374
  = C_depths_412 (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool)
                 (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer)
                 (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer) Integer
                 (T_Owner_118 -> Bool) Integer Bool
                 (MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> T_Owner_118)
                 (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer)
-- Once.CCC.Codegen.StackDepth.Depths.bnd
d_bnd_394 ::
  T_Depths_374 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_bnd_394 v0
  = case coe v0 of
      C_depths_412 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.dep
d_dep_396 ::
  T_Depths_374 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer
d_dep_396 v0
  = case coe v0 of
      C_depths_412 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.past
d_past_398 ::
  T_Depths_374 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer
d_past_398 v0
  = case coe v0 of
      C_depths_412 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.past₀
d_past'8320'_400 :: T_Depths_374 -> Integer
d_past'8320'_400 v0
  = case coe v0 of
      C_depths_412 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.clo-chk
d_clo'45'chk_402 :: T_Depths_374 -> T_Owner_118 -> Bool
d_clo'45'chk_402 v0
  = case coe v0 of
      C_depths_412 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.clo-dep
d_clo'45'dep_404 :: T_Depths_374 -> Integer
d_clo'45'dep_404 v0
  = case coe v0 of
      C_depths_412 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.sig-chk
d_sig'45'chk_406 :: T_Depths_374 -> Bool
d_sig'45'chk_406 v0
  = case coe v0 of
      C_depths_412 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.lown
d_lown_408 ::
  T_Depths_374 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> T_Owner_118
d_lown_408 v0
  = case coe v0 of
      C_depths_412 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Depths.room
d_room_410 ::
  T_Depths_374 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer
d_room_410 v0
  = case coe v0 of
      C_depths_412 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.pastO
d_pastO_414 :: T_Depths_374 -> T_Owner_118 -> Integer
d_pastO_414 v0 v1
  = case coe v1 of
      C_o'45'start_120 -> coe d_past'8320'_400 (coe v0)
      C_o'45'entry_122 v2 -> coe d_past_398 v0 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.chk
d_chk_422 ::
  T_Depths_374 ->
  T_Owner_118 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_chk_422 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
      (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe d_bnd_394 v0 v2))
      (coe
         d__'8801''7495''7484'__124 (coe v1)
         (coe C_o'45'entry_122 (coe v2)))
-- Once.CCC.Codegen.StackDepth.cost-k
d_cost'45'k_430 ::
  T_Depths_374 -> T_Owner_118 -> T_Kind_142 -> Integer
d_cost'45'k_430 v0 v1 v2
  = case coe v2 of
      C_k'45'call_144 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_chk_422 (coe v0) (coe v1) (coe v3)) (coe (0 :: Integer))
             (coe addInt (coe (1 :: Integer)) (coe d_dep_396 v0 v3))
      C_k'45'clo_146
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_clo'45'chk_402 v0 v1) (coe (0 :: Integer))
             (coe addInt (coe (1 :: Integer)) (coe d_clo'45'dep_404 (coe v0)))
      C_k'45'sig_148 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_sig'45'chk_406 (coe v0)) (coe (0 :: Integer))
             (coe d_words'45'of_56 (coe d_room_410 (coe v0)) (coe v3))
      C_k'45'entry_150 v3 v4 -> coe (0 :: Integer)
      C_k'45'label_152 v3 -> coe (0 :: Integer)
      C_k'45'jump_154 v3 -> coe (0 :: Integer)
      C_k'45'branch_156 v3 -> coe (0 :: Integer)
      C_k'45'ret_158 -> coe (0 :: Integer)
      C_k'45'start_160 v3 -> coe (0 :: Integer)
      C_k'45'none_162 -> coe (0 :: Integer)
      C_k'45'top_164 -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.cost
d_cost_480 ::
  T_Depths_374 ->
  T_Owner_118 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  Integer
d_cost_480 v0 v1 v2
  = coe d_cost'45'k_430 (coe v0) (coe v1) (coe d_kind_194 (coe v2))
-- Once.CCC.Codegen.StackDepth.thunk-ok
d_thunk'45'ok_488 ::
  T_Depths_374 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_thunk'45'ok_488 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v2
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
             (coe d_dep_396 v0 v1) (coe d_clo'45'dep_404 (coe v0))
      MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.extra-k
d_extra'45'k_496 ::
  T_Depths_374 -> T_Owner_118 -> T_Kind_142 -> Bool
d_extra'45'k_496 v0 v1 v2
  = case coe v2 of
      C_k'45'call_144 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_k'45'clo_146 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_k'45'sig_148 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_k'45'entry_150 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                (coe addInt (coe d_past_398 v0 v3) (coe v4)) (coe d_dep_396 v0 v3))
             (coe d_thunk'45'ok_488 (coe v0) (coe v3))
      C_k'45'label_152 v3
        -> coe d__'8801''7495''7484'__124 (coe d_lown_408 v0 v3) (coe v1)
      C_k'45'jump_154 v3
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
             (coe d_pastO_414 (coe v0) (coe d_lown_408 v0 v3))
             (coe d_pastO_414 (coe v0) (coe v1))
      C_k'45'branch_156 v3
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
             (coe d_pastO_414 (coe v0) (coe d_lown_408 v0 v3))
             (coe d_pastO_414 (coe v0) (coe v1))
      C_k'45'ret_158 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_k'45'start_160 v3
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
             (coe d_pastO_414 (coe v0) (coe v1)) (coe v3)
      C_k'45'none_162 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_k'45'top_164 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.ok-at
d_ok'45'at_554 ::
  T_Depths_374 ->
  T_Owner_118 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 -> Bool
d_ok'45'at_554 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
         (coe d_cost_480 (coe v0) (coe v1) (coe v2))
         (coe d_pastO_414 (coe v0) (coe v1)))
      (coe d_extra'45'k_496 (coe v0) (coe v1) (coe d_kind_194 (coe v2)))
-- Once.CCC.Codegen.StackDepth.fall-ok
d_fall'45'ok_562 ::
  T_Depths_374 -> T_Owner_118 -> Bool -> T_Owner_118 -> Bool
d_fall'45'ok_562 v0 v1 v2 v3
  = if coe v2
      then coe
             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
             (coe d_pastO_414 (coe v0) (coe v3))
             (coe d_pastO_414 (coe v0) (coe v1))
      else coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
-- Once.CCC.Codegen.StackDepth.consistent-from
d_consistent'45'from_576 ::
  T_Depths_374 ->
  T_Owner_118 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] -> Bool
d_consistent'45'from_576 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                d_ok'45'at_554 (coe v0) (coe d_own_226 (coe v1) (coe v4)) (coe v4))
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   d_fall'45'ok_562 (coe v0) (coe v1) (coe v2)
                   (coe d_own_226 (coe v1) (coe v4)))
                (coe
                   d_consistent'45'from_576 (coe v0) (coe d_own_226 (coe v1) (coe v4))
                   (coe d_falls'45'k_256 (coe d_kind_194 (coe v4))) (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.consistent?
d_consistent'63'_594 ::
  T_Depths_374 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] -> Bool
d_consistent'63'_594 v0 v1
  = coe
      d_consistent'45'from_576 (coe v0) (coe C_o'45'start_120)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v1)
-- Once.CCC.Codegen.StackDepth.jumps-k
d_jumps'45'k_600 ::
  T_Kind_142 -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> ()
d_jumps'45'k_600 = erased
-- Once.CCC.Codegen.StackDepth.jumps-to
d_jumps'45'to_612 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> ()
d_jumps'45'to_612 = erased
-- Once.CCC.Codegen.StackDepth.jumps-not-entry
d_jumps'45'not'45'entry_624 ::
  T_Kind_142 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jumps'45'not'45'entry_624 = erased
-- Once.CCC.Codegen.StackDepth.Cert
d_Cert_634 a0 a1 = ()
data T_Cert_634
  = C_constructor_732 (Integer ->
                       MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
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
                       MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
                       MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Data.Nat.Base.T__'8804'__22)
-- Once.CCC.Codegen.StackDepth.Cert.cost-le
d_cost'45'le_690 ::
  T_Cert_634 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_cost'45'le_690 v0
  = case coe v0 of
      C_constructor_732 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Cert.dep-le
d_dep'45'le_698 ::
  T_Cert_634 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_dep'45'le_698 v0
  = case coe v0 of
      C_constructor_732 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Cert.clo-le
d_clo'45'le_706 ::
  T_Cert_634 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_clo'45'le_706 v0
  = case coe v0 of
      C_constructor_732 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Cert.jump-le
d_jump'45'le_714 ::
  T_Cert_634 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_jump'45'le_714 v0
  = case coe v0 of
      C_constructor_732 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Cert.start-le
d_start'45'le_722 ::
  T_Cert_634 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_start'45'le_722 v0
  = case coe v0 of
      C_constructor_732 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.Cert.fall-le
d_fall'45'le_730 ::
  T_Cert_634 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_fall'45'le_730 v0
  = case coe v0 of
      C_constructor_732 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.∧-l
d_'8743''45'l_738 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'l_738 = erased
-- Once.CCC.Codegen.StackDepth.∧-r
d_'8743''45'r_744 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'r_744 = erased
-- Once.CCC.Codegen.StackDepth.≤ᵇ-sound
d_'8804''7495''45'sound_752 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_'8804''7495''45'sound_752 v0 ~v1 ~v2
  = du_'8804''7495''45'sound_752 v0
du_'8804''7495''45'sound_752 ::
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_'8804''7495''45'sound_752 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''7495''8658''8804'_2854
      (coe v0)
-- Once.CCC.Codegen.StackDepth.rest-of
d_rest'45'of_770 ::
  T_Depths_374 ->
  T_Owner_118 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rest'45'of_770 = erased
-- Once.CCC.Codegen.StackDepth.ok-of
d_ok'45'of_796 ::
  T_Depths_374 ->
  T_Owner_118 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ok'45'of_796 = erased
-- Once.CCC.Codegen.StackDepth.fall-of
d_fall'45'of_844 ::
  T_Depths_374 ->
  T_Owner_118 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_fall'45'of_844 v0 v1 ~v2 v3 ~v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10
  = du_fall'45'of_844 v0 v1 v3 v5
du_fall'45'of_844 ::
  T_Depths_374 ->
  T_Owner_118 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_fall'45'of_844 v0 v1 v2 v3
  = case coe v2 of
      (:) v4 v5
        -> case coe v3 of
             0 -> coe
                    seq (coe v5)
                    (coe
                       du_'8804''7495''45'sound_752
                       (coe
                          d_pastO_414 (coe v0)
                          (coe d_owner'45'from_280 (coe v1) (coe v2) (coe (1 :: Integer)))))
             _ -> let v6 = subInt (coe v3) (coe (1 :: Integer)) in
                  coe
                    (coe
                       du_fall'45'of_844 (coe v0) (coe d_own_226 (coe v1) (coe v4))
                       (coe v5) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.extra-of
d_extra'45'of_898 ::
  T_Depths_374 ->
  T_Owner_118 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_extra'45'of_898 = erased
-- Once.CCC.Codegen.StackDepth.label-owner
d_label'45'owner_950 ::
  T_Depths_374 ->
  T_Owner_118 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_label'45'owner_950 = erased
-- Once.CCC.Codegen.StackDepth.jump-k
d_jump'45'k_968 ::
  T_Depths_374 ->
  T_Owner_118 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  T_Kind_142 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_jump'45'k_968 v0 ~v1 v2 v3 ~v4 ~v5 = du_jump'45'k_968 v0 v2 v3
du_jump'45'k_968 ::
  T_Depths_374 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  T_Kind_142 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_jump'45'k_968 v0 v1 v2
  = coe
      seq (coe v2)
      (coe
         du_'8804''7495''45'sound_752
         (coe d_pastO_414 (coe v0) (coe d_lown_408 v0 v1)))
-- Once.CCC.Codegen.StackDepth.jump-at
d_jump'45'at_1002 ::
  T_Depths_374 ->
  T_Owner_118 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_jump'45'at_1002 v0 ~v1 ~v2 v3 v4 v5 ~v6 ~v7
  = du_jump'45'at_1002 v0 v3 v4 v5
du_jump'45'at_1002 ::
  T_Depths_374 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_jump'45'at_1002 v0 v1 v2 v3
  = coe du_go_1026 (coe v0) (coe v3) (coe d_at_300 (coe v1) (coe v2))
-- Once.CCC.Codegen.StackDepth._.go
d_go_1026 ::
  T_Depths_374 ->
  T_Owner_118 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_go_1026 v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 v8 ~v9 ~v10
  = du_go_1026 v0 v5 v8
du_go_1026 ::
  T_Depths_374 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_go_1026 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe du_jump'45'k_968 (coe v0) (coe v1) (coe d_kind_194 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.StackDepth.entry-ok
d_entry'45'ok_1042 ::
  T_Depths_374 ->
  T_Owner_118 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_entry'45'ok_1042 ~v0 ~v1 ~v2 ~v3 ~v4 = du_entry'45'ok_1042
du_entry'45'ok_1042 :: MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_entry'45'ok_1042
  = coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased
-- Once.CCC.Codegen.StackDepth.cert-of
d_cert'45'of_1058 ::
  T_Depths_374 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Cert_634
d_cert'45'of_1058 v0 v1 ~v2 = du_cert'45'of_1058 v0 v1
du_cert'45'of_1058 ::
  T_Depths_374 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  T_Cert_634
du_cert'45'of_1058 v0 v1
  = coe
      C_constructor_732
      (coe
         (\ v2 v3 v4 ->
            coe
              du_'8804''7495''45'sound_752
              (coe d_cost_480 (coe v0) (coe d_owner_298 v1 v2) (coe v3))))
      (coe
         (\ v2 v3 v4 v5 ->
            coe
              du_'8804''7495''45'sound_752
              (coe addInt (coe d_past_398 v0 v3) (coe v4))))
      (coe
         (\ v2 v3 v4 v5 ->
            coe
              du_'8804''7495''45'sound_752
              (coe
                 d_dep_396 v0
                 (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v3)))))
      (coe
         (\ v2 v3 v4 v5 v6 ->
            coe du_jump'45'at_1002 (coe v0) (coe v1) (coe v2) (coe v4)))
      (coe
         (\ v2 v3 v4 v5 ->
            coe
              du_'8804''7495''45'sound_752
              (coe d_pastO_414 (coe v0) (coe d_owner_298 v1 v2))))
      (\ v2 v3 v4 v5 v6 v7 ->
         coe du_fall'45'of_844 (coe v0) (coe C_o'45'start_120) (coe v1) v2)
-- Once.CCC.Codegen.StackDepth._.cs
d_cs_1070 ::
  T_Depths_374 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cs_1070 = erased
-- Once.CCC.Codegen.StackDepth.T₀
d_T'8320'_1126 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer -> T_Depths_374
d_T'8320'_1126 v0 v1
  = coe
      C_depths_412
      (coe (\ v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
      (coe (\ v2 -> v1)) (coe (\ v2 -> 0 :: Integer))
      (coe (0 :: Integer))
      (coe (\ v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
      (coe v1) (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
      (coe (\ v2 -> coe C_o'45'start_120)) (coe v0)
-- Once.CCC.Codegen.StackDepth.cost₀-k
d_cost'8320''45'k_1150 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  T_Owner_118 ->
  T_Kind_142 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cost'8320''45'k_1150 = erased
-- Once.CCC.Codegen.StackDepth.pastO₀
d_pastO'8320'_1228 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  T_Owner_118 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pastO'8320'_1228 = erased
-- Once.CCC.Codegen.StackDepth.cert₀
d_cert'8320'_1250 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  T_Cert_634
d_cert'8320'_1250 v0 v1 ~v2 v3 = du_cert'8320'_1250 v0 v1 v3
du_cert'8320'_1250 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  T_Cert_634
du_cert'8320'_1250 v0 v1 v2
  = coe
      C_constructor_732
      (coe (\ v3 v4 v5 -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
      (coe (\ v3 v4 v5 v6 -> coe v2 v3 v4 v5 v6))
      (coe
         (\ v3 v4 v5 v6 ->
            MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
              (coe
                 d_dep_396 (d_T'8320'_1126 (coe v0) (coe v1))
                 (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v4)))))
      (coe
         (\ v3 v4 v5 v6 v7 -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
      (coe
         (\ v3 v4 v5 v6 -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
      (coe
         (\ v3 v4 v5 v6 v7 v8 ->
            coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
