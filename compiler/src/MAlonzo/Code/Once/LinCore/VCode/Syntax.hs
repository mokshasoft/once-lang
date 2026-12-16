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

module MAlonzo.Code.Once.LinCore.VCode.Syntax where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode.Syntax._.Sig
d_Sig_12 a0 = ()
-- Once.LinCore.VCode.Syntax._.Sig.info
d_info_18 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_18 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.VCode.Syntax._.Sig.sA
d_sA_20 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_20 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.VCode.Syntax._.Sig.sB
d_sB_22 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_22 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.VCode.Syntax.VIns
d_VIns_26 a0 a1 = ()
data T_VIns_26
  = C_vmov_34 AgdaAny AgdaAny | C_vld_42 AgdaAny AgdaAny Integer |
    C_vst_50 AgdaAny Integer AgdaAny |
    C_vaddr_58 AgdaAny AgdaAny Integer | C_valloc_64 AgdaAny Integer |
    C_vfree_70 AgdaAny Integer |
    C_vlit_76 MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
              AgdaAny AgdaAny |
    C_vtag_82 AgdaAny Integer |
    C_vcode_86 AgdaAny MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_vop_94 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 [AgdaAny]
             [AgdaAny] |
    C_vnz_100 AgdaAny AgdaAny | C_vz_106 AgdaAny AgdaAny |
    C_vcall_112 MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 [AgdaAny]
                [AgdaAny] |
    C_vcallc_122 AgdaAny Integer [AgdaAny] [AgdaAny] |
    C_vfreec_130 AgdaAny AgdaAny Integer | C_vpush_134 AgdaAny |
    C_vpop_138 AgdaAny | C_vpushz_144 AgdaAny Integer
-- Once.LinCore.VCode.Syntax.VCode
d_VCode_148 a0 a1 = ()
data T_VCode_148
  = C__'10814'__152 T_VIns_26 T_VCode_148 |
    C_jmp_156 Integer [AgdaAny] |
    C_brt_164 AgdaAny Integer [AgdaAny] Integer [AgdaAny] |
    C_ret_166 [AgdaAny] | C_leave_168
-- Once.LinCore.VCode.Syntax.VBlock
d_VBlock_172 a0 a1 = ()
data T_VBlock_172 = C_vblock_184 [AgdaAny] T_VCode_148
-- Once.LinCore.VCode.Syntax.VBlock.params
d_params_180 :: T_VBlock_172 -> [AgdaAny]
d_params_180 v0
  = case coe v0 of
      C_vblock_184 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VBlock.body
d_body_182 :: T_VBlock_172 -> T_VCode_148
d_body_182 v0
  = case coe v0 of
      C_vblock_184 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun
d_VFun_188 a0 a1 = ()
data T_VFun_188
  = C_vfun_216 MAlonzo.Code.Once.CCC.Label.T_EntryId_22 Integer
               [AgdaAny] T_VCode_148 [T_VBlock_172] Integer
-- Once.LinCore.VCode.Syntax.VFun.name
d_name_204 ::
  T_VFun_188 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_204 v0
  = case coe v0 of
      C_vfun_216 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.frame
d_frame_206 :: T_VFun_188 -> Integer
d_frame_206 v0
  = case coe v0 of
      C_vfun_216 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.params
d_params_208 :: T_VFun_188 -> [AgdaAny]
d_params_208 v0
  = case coe v0 of
      C_vfun_216 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.entry
d_entry_210 :: T_VFun_188 -> T_VCode_148
d_entry_210 v0
  = case coe v0 of
      C_vfun_216 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.blocks
d_blocks_212 :: T_VFun_188 -> [T_VBlock_172]
d_blocks_212 v0
  = case coe v0 of
      C_vfun_216 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.retw
d_retw_214 :: T_VFun_188 -> Integer
d_retw_214 v0
  = case coe v0 of
      C_vfun_216 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.W
d_W_248 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  ()
d_W_248 = erased
-- Once.LinCore.VCode.Syntax.Step.Env
d_Env_250 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  ()
d_Env_250 = erased
-- Once.LinCore.VCode.Syntax.Step.set
d_set_252 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_set_252 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 v8
  = du_set_252 v3 v5 v6 v7 v8
du_set_252 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_set_252 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
         (coe v0 v4 v2))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3))
      (coe v1 v4)
-- Once.LinCore.VCode.Syntax.Step.sets
d_sets_262 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_sets_262 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_sets_262 v3 v5 v6 v7
du_sets_262 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_262 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v1
      (:) v4 v5
        -> case coe v3 of
             [] -> coe v1
             (:) v6 v7
               -> coe
                    du_sets_262 (coe v0)
                    (coe du_set_252 (coe v0) (coe v1) (coe v4) (coe v6)) (coe v5)
                    (coe v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.gets
d_gets_282 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_gets_282 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_gets_282 v5 v6
du_gets_282 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_282 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v4 ->
                coe
                  MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                  (\ v5 ->
                     coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4) (coe v5)))
                  (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                  (coe du_gets_282 (coe v0) (coe v3)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v0 v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.Mem
d_Mem_296 a0 a1 a2 a3 a4 = ()
data T_Mem_296
  = C_mem_306 MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1022
              MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1404
-- Once.LinCore.VCode.Syntax.Step.Mem.loc
d_loc_302 ::
  T_Mem_296 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1022
d_loc_302 v0
  = case coe v0 of
      C_mem_306 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.Mem.alloc
d_alloc_304 ::
  T_Mem_296 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1404
d_alloc_304 v0
  = case coe v0 of
      C_mem_306 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.faultM
d_faultM_308 :: T_Mem_296 -> T_Mem_296
d_faultM_308 v0
  = case coe v0 of
      C_mem_306 v1 v2
        -> coe
             C_mem_306
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1058
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1042 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1044 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1046 (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1050 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1052 (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1056 (coe v1)))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.run
d_run_314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664 ->
  T_Mem_296 -> T_Mem_296
d_run_314 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_run_314 v1 v5 v6
du_run_314 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664 ->
  T_Mem_296 -> T_Mem_296
du_run_314 v0 v1 v2
  = case coe v2 of
      C_mem_306 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_gate'45'ok_1190 (coe v0)
                (coe v1) (coe v3) (coe v4))
             (coe
                C_mem_306
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6838
                      (coe v0) (coe v1) (coe v3) (coe v4)))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6838
                      (coe v0) (coe v1) (coe v3) (coe v4))))
             (coe
                C_mem_306
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1058
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1042 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1044 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1046 (coe v3))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1050 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1052 (coe v3))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1056 (coe v3)))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.withI
d_withI_324 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
d_withI_324 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_withI_324 v5 v6
du_withI_324 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
du_withI_324 v0 v1
  = case coe v1 of
      C_mem_306 v2 v3
        -> coe
             C_mem_306
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1058
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeReg_184
                   (MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1042 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) v0)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1044 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1046 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1048 (coe v2))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1050 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1052 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1054 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1056 (coe v2)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.withO
d_withO_326 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
d_withO_326 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_withO_326 v5 v6
du_withO_326 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
du_withO_326 v0 v1
  = case coe v1 of
      C_mem_306 v2 v3
        -> coe
             C_mem_306
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1058
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeReg_184
                   (MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1042 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) v0)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1044 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1046 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1048 (coe v2))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1050 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1052 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1054 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1056 (coe v2)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.outOf
d_outOf_340 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  T_Mem_296 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_340 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_outOf_340 v5
du_outOf_340 ::
  T_Mem_296 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_340 v0
  = case coe v0 of
      C_mem_306 v1 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1042 (coe v1))
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.named
d_named_344 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_named_344 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_named_344 v3 v5 v6 v7
du_named_344 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_named_344 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         du_set_252 (coe v0) (coe v2) (coe v1) (coe du_outOf_340 (coe v3)))
      (coe v3)
-- Once.LinCore.VCode.Syntax.Step.use
d_use_354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_296 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_296 -> AgdaAny) -> AgdaAny
d_use_354 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10
  = du_use_354 v6 v7 v8 v9 v10
du_use_354 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_296 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_296 -> AgdaAny) -> AgdaAny
du_use_354 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 v3
      (coe
         v4
         (coe
            C_mem_306
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1058
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1042
                  (coe d_loc_302 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1044
                  (coe d_loc_302 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1046
                  (coe d_loc_302 (coe v2)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1050
                  (coe d_loc_302 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1052
                  (coe d_loc_302 (coe v2)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1056
                  (coe d_loc_302 (coe v2))))
            (coe d_alloc_304 (coe v2))))
      (coe v0 v1)
-- Once.LinCore.VCode.Syntax.Step.bufIn
d_bufIn_366 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_296 -> T_Mem_296
d_bufIn_366 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_bufIn_366 v1 v5 v6 v7
du_bufIn_366 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_296 -> T_Mem_296
du_bufIn_366 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             du_bufIn_366 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
             (coe v5)
             (coe
                du_run_314 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3668
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3638 (coe v1)))
                (coe du_withO_326 (coe v4) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.bufOut
d_bufOut_380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  Integer ->
  Integer -> T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bufOut_380 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_bufOut_380 v1 v5 v6 v7
du_bufOut_380 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer -> T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bufOut_380 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v3)
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      du_outOf_340
                      (coe
                         du_run_314 (coe v0)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3666
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3648
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3638 (coe v1)))
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                         (coe v3)))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe
                         du_bufOut_380 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                         (coe v4)
                         (coe
                            du_run_314 (coe v0)
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3666
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3648
                                  (coe
                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3638
                                     (coe v1)))
                               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                            (coe v3)))))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      du_bufOut_380 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                      (coe v4)
                      (coe
                         du_run_314 (coe v0)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3666
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3648
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3638 (coe v1)))
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                         (coe v3)))))
-- Once.LinCore.VCode.Syntax.Step.Kind
d_Kind_396 a0 a1 a2 a3 a4 = ()
data T_Kind_396 = C_k'45'reg_398 | C_k'45'mem_400 | C_k'45'none_402
-- Once.LinCore.VCode.Syntax.Step.kind
d_kind_406 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_396
d_kind_406 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_kind_406 v6
du_kind_406 :: MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_396
du_kind_406 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94 -> coe C_k'45'none_402
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96 -> coe C_k'45'none_402
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98 -> coe C_k'45'reg_398
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100 -> coe C_k'45'reg_398
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v3 v4
        -> coe C_k'45'mem_400
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v3 v4
        -> coe C_k'45'mem_400
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.argM
d_argM_408 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  T_Kind_396 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_296 -> T_Mem_296
d_argM_408 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_argM_408 v1 v5 v6 v7
du_argM_408 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_396 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_296 -> T_Mem_296
du_argM_408 v0 v1 v2 v3
  = case coe v1 of
      C_k'45'reg_398
        -> case coe v2 of
             []
               -> coe
                    C_mem_306
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1058
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1042
                          (coe d_loc_302 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1044
                          (coe d_loc_302 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1046
                          (coe d_loc_302 (coe v3)))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1050
                          (coe d_loc_302 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1052
                          (coe d_loc_302 (coe v3)))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1056
                          (coe d_loc_302 (coe v3))))
                    (coe d_alloc_304 (coe v3))
             (:) v4 v5 -> coe du_withI_324 (coe v4) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_400
        -> coe
             du_run_314 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3666
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3646
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                du_run_314 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3666
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3650
                      (coe (0 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v3))
      C_k'45'none_402
        -> coe
             du_run_314 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3666
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3646
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                du_run_314 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3666
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3650
                      (coe (0 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.ansM
d_ansM_424 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  T_Kind_396 -> Integer -> T_Mem_296 -> T_Mem_296
d_ansM_424 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_ansM_424 v1 v5 v6 v7
du_ansM_424 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_396 -> Integer -> T_Mem_296 -> T_Mem_296
du_ansM_424 v0 v1 v2 v3
  = case coe v1 of
      C_k'45'reg_398 -> coe v3
      C_k'45'mem_400
        -> coe
             du_run_314 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3666
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3650
                   (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe v3)
      C_k'45'none_402 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.ansOut
d_ansOut_438 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  T_Kind_396 ->
  Integer ->
  Integer -> T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ansOut_438 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_ansOut_438 v1 v5 v6 v7 v8
du_ansOut_438 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_396 ->
  Integer ->
  Integer -> T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ansOut_438 v0 v1 v2 v3 v4
  = case coe v1 of
      C_k'45'reg_398
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe du_outOf_340 (coe v4))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v4)
      C_k'45'mem_400
        -> coe du_bufOut_380 (coe v0) (coe v2) (coe v3) (coe v4)
      C_k'45'none_402
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.opRun
d_opRun_458 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRun_458 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_opRun_458 v1 v5 v6 v7 v8
du_opRun_458 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opRun_458 v0 v1 v2 v3 v4
  = coe
      du_ansOut_438 (coe v0)
      (coe
         du_kind_406
         (coe
            MAlonzo.Code.Once.SigOp.Info.d_conB_122
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
      (coe MAlonzo.Code.Data.List.Base.du_length_268 v2) (coe v3)
      (coe
         du_run_314 (coe v0)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3676
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v1))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v1))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1)))
         (coe
            du_ansM_424 (coe v0)
            (coe
               du_kind_406
               (coe
                  MAlonzo.Code.Once.SigOp.Info.d_conB_122
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
            (coe
               du_argM_408 (coe v0)
               (coe
                  du_kind_406
                  (coe
                     MAlonzo.Code.Once.SigOp.Info.d_baseA_120
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
               (coe v2)
               (coe
                  du_bufIn_366 (coe v0) (coe (0 :: Integer)) (coe v2) (coe v4)))))
-- Once.LinCore.VCode.Syntax.Step.nzRun
d_nzRun_476 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
d_nzRun_476 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_nzRun_476 v1 v5 v6
du_nzRun_476 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
du_nzRun_476 v0 v1 v2
  = let v3
          = coe
              C_mem_306
              (coe
                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1058
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1042
                    (coe d_loc_302 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1044
                    (coe d_loc_302 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1046
                    (coe d_loc_302 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1050
                    (coe d_loc_302 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1052
                    (coe d_loc_302 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1056
                    (coe d_loc_302 (coe v2))))
              (coe d_alloc_304 (coe v2)) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v4 v5 v6
           -> case coe v5 of
                MAlonzo.Code.Once.Type.C_fits'45'int_26
                  -> coe
                       du_run_314 (coe v0)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3682
                          (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_844))
                       (coe
                          du_withO_326
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74
                             (coe MAlonzo.Code.Once.Spec.Type.C_Int_32) (coe v5) (coe v6))
                          (coe v2))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.VCode.Syntax.Step.zRun
d_zRun_486 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
d_zRun_486 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_zRun_486 v1 v5 v6
du_zRun_486 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
du_zRun_486 v0 v1 v2
  = coe
      du_run_314 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3682
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'z_846))
      (coe du_withO_326 (coe v1) (coe v2))
-- Once.LinCore.VCode.Syntax.Step.pushM
d_pushM_492 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
d_pushM_492 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_pushM_492 v1 v5 v6
du_pushM_492 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
du_pushM_492 v0 v1 v2
  = case coe v2 of
      C_mem_306 v3 v4
        -> coe
             C_mem_306
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_push'45'mem_2288 (coe v0)
                (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_enter'45'frame_1294 (coe v0)
                   (coe (1 :: Integer)) (coe v4))
                (coe v3))
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_enter'45'frame_1294 (coe v0)
                (coe (1 :: Integer)) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.pushIf
d_pushIf_500 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
d_pushIf_500 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_pushIf_500 v1 v5 v6 v7
du_pushIf_500 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
du_pushIf_500 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> if coe v4
             then coe v3
             else (case coe v2 of
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
                       -> coe du_pushM_492 (coe v0) (coe v5) (coe v3)
                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                       -> coe
                            C_mem_306
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1058
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1042
                                  (coe d_loc_302 (coe v3)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1044
                                  (coe d_loc_302 (coe v3)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1046
                                  (coe d_loc_302 (coe v3)))
                               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1050
                                  (coe d_loc_302 (coe v3)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1052
                                  (coe d_loc_302 (coe v3)))
                               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1056
                                  (coe d_loc_302 (coe v3))))
                            (coe d_alloc_304 (coe v3))
                     _ -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             C_mem_306
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1058
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1042
                   (coe d_loc_302 (coe v3)))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1044
                   (coe d_loc_302 (coe v3)))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1046
                   (coe d_loc_302 (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1050
                   (coe d_loc_302 (coe v3)))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1052
                   (coe d_loc_302 (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1056
                   (coe d_loc_302 (coe v3))))
             (coe d_alloc_304 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.pushzM
d_pushzM_516 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
d_pushzM_516 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_pushzM_516 v1 v5 v6 v7
du_pushzM_516 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
du_pushzM_516 v0 v1 v2 v3
  = coe
      du_pushIf_500 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.du_atWord_1160
            (coe d_loc_302 (coe v3)) (coe v1) (coe v2)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_atWord_1160
         (coe d_loc_302 (coe v3)) (coe v1) (coe v2))
      (coe v3)
-- Once.LinCore.VCode.Syntax.Step.popM
d_popM_526 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  T_Mem_296 -> T_Mem_296
d_popM_526 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_popM_526 v5
du_popM_526 :: T_Mem_296 -> T_Mem_296
du_popM_526 v0
  = case coe v0 of
      C_mem_306 v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1538
                   (coe v2))
                (coe (1 :: Integer)))
             (coe
                C_mem_306
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_pop'45'mem_2334
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1044 v1
                      (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1534
                         (coe v2))
                      (0 :: Integer))
                   v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_leave'45'frame_1316
                   (coe v2)))
             (coe
                C_mem_306
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1058
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1042 (coe v1))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1044 (coe v1))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1046 (coe v1))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1050 (coe v1))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1052 (coe v1))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1056 (coe v1)))
                (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.stepI
d_stepI_532 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_532 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_stepI_532 v1 v3 v4 v5 v6 v7
du_stepI_532 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_532 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      C_vmov_34 v6 v7
        -> coe
             du_use_354 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe du_set_252 (coe v1) (coe v4) (coe v6) (coe v8)) (coe v5)))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vld_42 v6 v7 v8
        -> coe
             du_use_354 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_named_344 (coe v1) (coe v6) (coe v4)
                     (coe
                        du_run_314 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3666
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3648
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3640
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v8)))
                           (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                        (coe du_withI_324 (coe v9) (coe v5)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vst_50 v6 v7 v8
        -> coe
             du_use_354 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_use_354 (coe v4) (coe v8) (coe v5)
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                             (coe
                                du_run_314 (coe v0)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3668
                                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                                   (coe
                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3640
                                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                      (coe v7)))
                                (coe
                                   du_withO_326 (coe v10) (coe du_withI_324 (coe v9) (coe v5))))))
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v10)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vaddr_58 v6 v7 v8
        -> coe
             du_use_354 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_named_344 (coe v1) (coe v6) (coe v4)
                     (coe
                        du_run_314 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3666
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3652
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v8))
                           (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                        (coe du_withI_324 (coe v9) (coe v5)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_valloc_64 v6 v7
        -> coe
             du_named_344 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_314 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3680
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7))
                (coe v5))
      C_vfree_70 v6 v7
        -> coe
             du_use_354 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe
                        du_run_314 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3686
                           (coe v7))
                        (coe du_withI_324 (coe v8) (coe v5)))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vlit_76 v6 v7 v8
        -> coe
             du_named_344 (coe v1) (coe v7) (coe v4)
             (coe du_run_314 (coe v0) (coe v2 v6 v8) (coe v5))
      C_vtag_82 v6 v7
        -> coe
             du_named_344 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_314 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3666
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3654 (coe v7))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v5))
      C_vcode_86 v6 v7
        -> coe
             du_named_344 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_314 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3666
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_3662 (coe v7))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v5))
      C_vop_94 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v9 ->
                coe
                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                  (coe
                     du_sets_262 (coe v1) (coe v4) (coe v8)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_opRun_458 (coe v0) (coe v6) (coe v9)
                           (coe MAlonzo.Code.Data.List.Base.du_length_268 v8) (coe v5))))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe
                        du_opRun_458 (coe v0) (coe v6) (coe v9)
                        (coe MAlonzo.Code.Data.List.Base.du_length_268 v8) (coe v5))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                (coe
                   C_mem_306
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1058
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1042
                         (coe d_loc_302 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1044
                         (coe d_loc_302 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1046
                         (coe d_loc_302 (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1050
                         (coe d_loc_302 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1052
                         (coe d_loc_302 (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1056
                         (coe d_loc_302 (coe v5))))
                   (coe d_alloc_304 (coe v5))))
             (coe du_gets_282 (coe v4) (coe v7))
      C_vnz_100 v6 v7
        -> coe
             du_use_354 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     du_named_344 (coe v1) (coe v6) (coe v4)
                     (coe du_nzRun_476 (coe v0) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vz_106 v6 v7
        -> coe
             du_use_354 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     du_named_344 (coe v1) (coe v6) (coe v4)
                     (coe du_zRun_486 (coe v0) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vcall_112 v6 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                C_mem_306
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1058
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1042
                      (coe d_loc_302 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1044
                      (coe d_loc_302 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1046
                      (coe d_loc_302 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1050
                      (coe d_loc_302 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1052
                      (coe d_loc_302 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1056
                      (coe d_loc_302 (coe v5))))
                (coe d_alloc_304 (coe v5)))
      C_vcallc_122 v6 v7 v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                C_mem_306
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1058
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1042
                      (coe d_loc_302 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1044
                      (coe d_loc_302 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1046
                      (coe d_loc_302 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1050
                      (coe d_loc_302 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1052
                      (coe d_loc_302 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1056
                      (coe d_loc_302 (coe v5))))
                (coe d_alloc_304 (coe v5)))
      C_vfreec_130 v6 v7 v8
        -> coe
             du_use_354 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_use_354 (coe v4) (coe v7) (coe v5)
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                             (coe
                                du_run_314 (coe v0)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3690
                                   (coe v8))
                                (coe
                                   du_withI_324 (coe v10) (coe du_withO_326 (coe v9) (coe v5))))))
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v10)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vpush_134 v6
        -> coe
             du_use_354 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v7 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe du_pushM_492 (coe v0) (coe v7) (coe v5))))
             (coe
                (\ v7 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v7)))
      C_vpop_138 v6
        -> coe
             du_named_344 (coe v1) (coe v6) (coe v4) (coe du_popM_526 (coe v5))
      C_vpushz_144 v6 v7
        -> coe
             du_use_354 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe du_pushzM_516 (coe v0) (coe v7) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine._.Env
d_Env_758 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) -> ()
d_Env_758 = erased
-- Once.LinCore.VCode.Syntax.Machine._.Kind
d_Kind_760 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Syntax.Machine._.Mem
d_Mem_762 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Syntax.Machine._.W
d_W_766 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) -> ()
d_W_766 = erased
-- Once.LinCore.VCode.Syntax.Machine._.ansM
d_ansM_768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  T_Kind_396 -> Integer -> T_Mem_296 -> T_Mem_296
d_ansM_768 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_ansM_768 v1
du_ansM_768 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_396 -> Integer -> T_Mem_296 -> T_Mem_296
du_ansM_768 v0 = coe du_ansM_424 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.ansOut
d_ansOut_770 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  T_Kind_396 ->
  Integer ->
  Integer -> T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ansOut_770 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_ansOut_770 v1
du_ansOut_770 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_396 ->
  Integer ->
  Integer -> T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ansOut_770 v0 = coe du_ansOut_438 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.argM
d_argM_772 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  T_Kind_396 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_296 -> T_Mem_296
d_argM_772 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_argM_772 v1
du_argM_772 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_396 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_296 -> T_Mem_296
du_argM_772 v0 = coe du_argM_408 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.bufIn
d_bufIn_774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_296 -> T_Mem_296
d_bufIn_774 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_bufIn_774 v1
du_bufIn_774 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_296 -> T_Mem_296
du_bufIn_774 v0 = coe du_bufIn_366 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.bufOut
d_bufOut_776 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  Integer ->
  Integer -> T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bufOut_776 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_bufOut_776 v1
du_bufOut_776 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer -> T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bufOut_776 v0 = coe du_bufOut_380 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.faultM
d_faultM_778 :: T_Mem_296 -> T_Mem_296
d_faultM_778 = coe d_faultM_308
-- Once.LinCore.VCode.Syntax.Machine._.gets
d_gets_780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_gets_780 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_gets_780
du_gets_780 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_780 = coe du_gets_282
-- Once.LinCore.VCode.Syntax.Machine._.kind
d_kind_788 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_396
d_kind_788 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_kind_788
du_kind_788 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_396
du_kind_788 v0 v1 = coe du_kind_406 v1
-- Once.LinCore.VCode.Syntax.Machine._.named
d_named_792 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_named_792 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_named_792 v3
du_named_792 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_named_792 v0 = coe du_named_344 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.nzRun
d_nzRun_794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
d_nzRun_794 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_nzRun_794 v1
du_nzRun_794 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
du_nzRun_794 v0 = coe du_nzRun_476 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.opRun
d_opRun_796 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRun_796 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_opRun_796 v1
du_opRun_796 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opRun_796 v0 = coe du_opRun_458 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.outOf
d_outOf_798 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  T_Mem_296 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_798 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_outOf_798
du_outOf_798 ::
  T_Mem_296 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_798 = coe du_outOf_340
-- Once.LinCore.VCode.Syntax.Machine._.popM
d_popM_800 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) -> T_Mem_296 -> T_Mem_296
d_popM_800 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_popM_800
du_popM_800 :: T_Mem_296 -> T_Mem_296
du_popM_800 = coe du_popM_526
-- Once.LinCore.VCode.Syntax.Machine._.pushIf
d_pushIf_802 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
d_pushIf_802 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_pushIf_802 v1
du_pushIf_802 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
du_pushIf_802 v0 = coe du_pushIf_500 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.pushM
d_pushM_804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
d_pushM_804 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_pushM_804 v1
du_pushM_804 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
du_pushM_804 v0 = coe du_pushM_492 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.pushzM
d_pushzM_806 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
d_pushzM_806 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_pushzM_806 v1
du_pushzM_806 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
du_pushzM_806 v0 = coe du_pushzM_516 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.run
d_run_808 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664 ->
  T_Mem_296 -> T_Mem_296
d_run_808 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_run_808 v1
du_run_808 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664 ->
  T_Mem_296 -> T_Mem_296
du_run_808 v0 = coe du_run_314 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.set
d_set_810 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_set_810 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_set_810 v3
du_set_810 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_set_810 v0 = coe du_set_252 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.sets
d_sets_812 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_sets_812 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_sets_812 v3
du_sets_812 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_812 v0 = coe du_sets_262 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.stepI
d_stepI_814 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_814 ~v0 v1 ~v2 v3 v4 ~v5 = du_stepI_814 v1 v3 v4
du_stepI_814 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_296 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_814 v0 v1 v2 = coe du_stepI_532 (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Syntax.Machine._.use
d_use_816 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_296 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_296 -> AgdaAny) -> AgdaAny
d_use_816 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_use_816
du_use_816 ::
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_296 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_296 -> AgdaAny) -> AgdaAny
du_use_816 v0 v1 v2 v3 v4 v5 = coe du_use_354 v1 v2 v3 v4 v5
-- Once.LinCore.VCode.Syntax.Machine._.withI
d_withI_818 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
d_withI_818 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_withI_818
du_withI_818 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
du_withI_818 = coe du_withI_324
-- Once.LinCore.VCode.Syntax.Machine._.withO
d_withO_820 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
d_withO_820 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_withO_820
du_withO_820 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
du_withO_820 = coe du_withO_326
-- Once.LinCore.VCode.Syntax.Machine._.zRun
d_zRun_822 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
d_zRun_822 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_zRun_822 v1
du_zRun_822 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_296 -> T_Mem_296
du_zRun_822 v0 = coe du_zRun_486 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.Mem.alloc
d_alloc_834 ::
  T_Mem_296 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1404
d_alloc_834 v0 = coe d_alloc_304 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.Mem.loc
d_loc_836 ::
  T_Mem_296 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1022
d_loc_836 v0 = coe d_loc_302 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine.VProg
d_VProg_852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) -> ()
d_VProg_852 = erased
-- Once.LinCore.VCode.Syntax.Machine.findFn
d_findFn_854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  [T_VFun_188] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe T_VFun_188
d_findFn_854 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_findFn_854 v6 v7
du_findFn_854 ::
  [T_VFun_188] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe T_VFun_188
du_findFn_854 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
                (coe
                   MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94
                   (coe d_name_204 (coe v2)) (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             (coe du_findFn_854 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.blockAt
d_blockAt_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  [T_VBlock_172] -> Integer -> Maybe T_VBlock_172
d_blockAt_864 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_blockAt_864 v6 v7
du_blockAt_864 :: [T_VBlock_172] -> Integer -> Maybe T_VBlock_172
du_blockAt_864 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_blockAt_864 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp
d_Susp_878 a0 a1 a2 a3 a4 a5 = ()
data T_Susp_878
  = C_susp_900 Integer [T_VBlock_172]
               (AgdaAny ->
                Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
               T_VCode_148 [AgdaAny]
-- Once.LinCore.VCode.Syntax.Machine.Susp.sframe
d_sframe_890 :: T_Susp_878 -> Integer
d_sframe_890 v0
  = case coe v0 of
      C_susp_900 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.sblocks
d_sblocks_892 :: T_Susp_878 -> [T_VBlock_172]
d_sblocks_892 v0
  = case coe v0 of
      C_susp_900 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.senv
d_senv_894 ::
  T_Susp_878 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_senv_894 v0
  = case coe v0 of
      C_susp_900 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.scode
d_scode_896 :: T_Susp_878 -> T_VCode_148
d_scode_896 v0
  = case coe v0 of
      C_susp_900 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.sres
d_sres_898 :: T_Susp_878 -> [AgdaAny]
d_sres_898 v0
  = case coe v0 of
      C_susp_900 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState
d_VState_902 a0 a1 a2 a3 a4 a5 = ()
data T_VState_902
  = C_vstate_928 Integer [T_VBlock_172] T_VCode_148
                 (AgdaAny ->
                  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
                 T_Mem_296 [T_Susp_878]
-- Once.LinCore.VCode.Syntax.Machine.VState.frame
d_frame_916 :: T_VState_902 -> Integer
d_frame_916 v0
  = case coe v0 of
      C_vstate_928 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.blocks
d_blocks_918 :: T_VState_902 -> [T_VBlock_172]
d_blocks_918 v0
  = case coe v0 of
      C_vstate_928 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.code
d_code_920 :: T_VState_902 -> T_VCode_148
d_code_920 v0
  = case coe v0 of
      C_vstate_928 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.env
d_env_922 ::
  T_VState_902 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_922 v0
  = case coe v0 of
      C_vstate_928 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.vmem
d_vmem_924 :: T_VState_902 -> T_Mem_296
d_vmem_924 v0
  = case coe v0 of
      C_vstate_928 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.stack
d_stack_926 :: T_VState_902 -> [T_Susp_878]
d_stack_926 v0
  = case coe v0 of
      C_vstate_928 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.∅
d_'8709'_930 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_'8709'_930 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_'8709'_930
du_'8709'_930 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_'8709'_930 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Syntax.Machine.enterM
d_enterM_932 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) -> Integer -> T_Mem_296 -> T_Mem_296
d_enterM_932 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_enterM_932 v1 v6 v7
du_enterM_932 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_Mem_296 -> T_Mem_296
du_enterM_932 v0 v1 v2
  = case coe v2 of
      C_mem_306 v3 v4
        -> coe
             C_mem_306
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1058
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1042 (coe v3))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_clear'45'frame_1680 (coe v0)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1044 (coe v3))
                   (coe
                      MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_136 v0
                      (coe
                         MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_136 v0
                         (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1534
                            (coe v4))
                         (1 :: Integer))
                      v1)
                   (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1046 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1048 (coe v3))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1050 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1052 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1054 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1056 (coe v3)))
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_grow'45'frame_1762 (coe v0)
                (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_enter'45'call_1300 (coe v0)
                   (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.leaveM
d_leaveM_942 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) -> Integer -> T_Mem_296 -> T_Mem_296
d_leaveM_942 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_leaveM_942 v6 v7
du_leaveM_942 :: Integer -> T_Mem_296 -> T_Mem_296
du_leaveM_942 v0 v1
  = case coe v1 of
      C_mem_306 v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1538
                   (coe v3)))
             (coe
                C_mem_306 (coe v2)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_leave'45'frame_1316
                   (coe v3)))
             (coe
                C_mem_306
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1058
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1042 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1044 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1046 (coe v2))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1050 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1052 (coe v2))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1056 (coe v2)))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.faultS
d_faultS_950 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) -> T_VState_902 -> T_VState_902
d_faultS_950 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_faultS_950 v6
du_faultS_950 :: T_VState_902 -> T_VState_902
du_faultS_950 v0
  = coe
      C_vstate_928 (coe d_frame_916 (coe v0)) (coe d_blocks_918 (coe v0))
      (coe d_code_920 (coe v0)) (coe d_env_922 (coe v0))
      (coe
         C_mem_306
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1058
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1042
               (coe d_loc_302 (coe d_vmem_924 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1044
               (coe d_loc_302 (coe d_vmem_924 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1046
               (coe d_loc_302 (coe d_vmem_924 (coe v0))))
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1050
               (coe d_loc_302 (coe d_vmem_924 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1052
               (coe d_loc_302 (coe d_vmem_924 (coe v0))))
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1056
               (coe d_loc_302 (coe d_vmem_924 (coe v0)))))
         (coe d_alloc_304 (coe d_vmem_924 (coe v0))))
      (coe d_stack_926 (coe v0))
-- Once.LinCore.VCode.Syntax.Machine.callS
d_callS_954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  T_VState_902 ->
  Maybe T_VFun_188 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VCode_148 -> [AgdaAny] -> T_VState_902
d_callS_954 ~v0 v1 ~v2 v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_callS_954 v1 v3 v5 v6 v7 v8 v9 v10
du_callS_954 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (T_VFun_188 -> Integer) ->
  T_VState_902 ->
  Maybe T_VFun_188 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VCode_148 -> [AgdaAny] -> T_VState_902
du_callS_954 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             C_vstate_928 (coe v2 v8) (coe d_blocks_212 (coe v8))
             (coe d_entry_210 (coe v8))
             (coe
                du_sets_262 (coe v1) (\ v9 -> coe du_'8709'_930)
                (coe d_params_208 (coe v8)) (coe v5))
             (coe du_enterM_932 (coe v0) (coe v2 v8) (coe d_vmem_924 (coe v3)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   C_susp_900 (coe d_frame_916 (coe v3)) (coe d_blocks_918 (coe v3))
                   (coe d_env_922 (coe v3)) (coe v6) (coe v7))
                (coe d_stack_926 (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_faultS_950 (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.jumpS
d_jumpS_974 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  T_VState_902 -> Integer -> [AgdaAny] -> T_VState_902
d_jumpS_974 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_jumpS_974 v3 v6 v7 v8
du_jumpS_974 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  T_VState_902 -> Integer -> [AgdaAny] -> T_VState_902
du_jumpS_974 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v4 ->
         coe
           MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
           (\ v5 ->
              coe
                C_vstate_928 (coe d_frame_916 (coe v1)) (coe d_blocks_918 (coe v1))
                (coe d_body_182 (coe v4))
                (coe
                   du_sets_262 (coe v0) (coe d_env_922 (coe v1))
                   (coe d_params_180 (coe v4)) (coe v5))
                (coe d_vmem_924 (coe v1)) (coe d_stack_926 (coe v1)))
           (coe du_faultS_950 (coe v1))
           (coe du_gets_282 (coe d_env_922 (coe v1)) (coe v3)))
      (coe du_faultS_950 (coe v1))
      (coe du_blockAt_864 (coe d_blocks_918 (coe v1)) (coe v2))
-- Once.LinCore.VCode.Syntax.Machine.retS
d_retS_986 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  T_VState_902 ->
  [T_Susp_878] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VState_902
d_retS_986 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_retS_986 v3 v6 v7 v8
du_retS_986 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  T_VState_902 ->
  [T_Susp_878] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VState_902
du_retS_986 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe du_faultS_950 (coe v1)
      (:) v4 v5
        -> case coe v4 of
             C_susp_900 v6 v7 v8 v9 v10
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
                      -> coe
                           C_vstate_928 (coe v6) (coe v7) (coe v9)
                           (coe du_sets_262 (coe v0) (coe v8) (coe v10) (coe v11))
                           (coe
                              du_leaveM_942 (coe d_frame_916 (coe v1)) (coe d_vmem_924 (coe v1)))
                           (coe v5)
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                      -> coe du_faultS_950 (coe v1)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.codeEntry
d_codeEntry_1022 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  T_Mem_296 -> Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_codeEntry_1022 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_codeEntry_1022 v6
du_codeEntry_1022 ::
  T_Mem_296 -> Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_codeEntry_1022 v0
  = coe du_codeOf_1030 (coe du_outOf_340 (coe v0))
-- Once.LinCore.VCode.Syntax.Machine._.codeOf
d_codeOf_1030 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  T_Mem_296 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_codeOf_1030 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_codeOf_1030 v7
du_codeOf_1030 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_codeOf_1030 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v2
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v2))
         _ -> coe v1)
-- Once.LinCore.VCode.Syntax.Machine.stepS
d_stepS_1034 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  [T_VFun_188] -> T_VState_902 -> T_VState_902
d_stepS_1034 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_stepS_1034 v1 v3 v4 v5 v6 v7
du_stepS_1034 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  [T_VFun_188] -> T_VState_902 -> T_VState_902
du_stepS_1034 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1048
         (coe d_loc_302 (coe d_vmem_924 (coe v5))))
      (coe v5)
      (coe
         du_go_1048 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe d_code_920 (coe v5)))
-- Once.LinCore.VCode.Syntax.Machine._.e
d_e_1044 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  [T_VFun_188] ->
  T_VState_902 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_e_1044 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_e_1044 v7
du_e_1044 ::
  T_VState_902 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_e_1044 v0 = coe d_env_922 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.m
d_m_1046 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  [T_VFun_188] -> T_VState_902 -> T_Mem_296
d_m_1046 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_m_1046 v7
du_m_1046 :: T_VState_902 -> T_Mem_296
du_m_1046 v0 = coe d_vmem_924 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.go
d_go_1048 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  [T_VFun_188] -> T_VState_902 -> T_VCode_148 -> T_VState_902
d_go_1048 ~v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_go_1048 v1 v3 v4 v5 v6 v7 v8
du_go_1048 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  [T_VFun_188] -> T_VState_902 -> T_VCode_148 -> T_VState_902
du_go_1048 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      C__'10814'__152 v7 v8
        -> let v9
                 = coe
                     C_vstate_928 (coe d_frame_916 (coe v5)) (coe d_blocks_918 (coe v5))
                     (coe v8)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_stepI_532 (coe v0) (coe v1) (coe v2) (coe v7)
                           (coe du_e_1044 (coe v5)) (coe du_m_1046 (coe v5))))
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                        (coe
                           du_stepI_532 (coe v0) (coe v1) (coe v2) (coe v7)
                           (coe du_e_1044 (coe v5)) (coe du_m_1046 (coe v5))))
                     (coe d_stack_926 (coe v5)) in
           coe
             (case coe v7 of
                C_vcall_112 v10 v11 v12
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                       (\ v13 ->
                          coe
                            du_callS_954 (coe v0) (coe v1) (coe v3) (coe v5)
                            (coe
                               du_findFn_854 (coe v4)
                               (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v10)))
                            (coe v13) (coe v8) (coe v12))
                       (coe du_faultS_950 (coe v5))
                       (coe du_gets_282 (coe du_e_1044 (coe v5)) (coe v11))
                C_vcallc_122 v10 v11 v12 v13
                  -> coe
                       du_use_354 (coe du_e_1044 (coe v5)) (coe v10)
                       (coe du_m_1046 (coe v5))
                       (coe
                          (\ v14 ->
                             coe
                               MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                               (\ v15 ->
                                  coe
                                    MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                                    (\ v16 ->
                                       coe
                                         du_callS_954 (coe v0) (coe v1) (coe v3)
                                         (coe
                                            C_vstate_928 (coe d_frame_916 (coe v5))
                                            (coe d_blocks_918 (coe v5)) (coe d_code_920 (coe v5))
                                            (coe d_env_922 (coe v5))
                                            (coe
                                               du_run_314 (coe v0)
                                               (coe
                                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3666
                                                  (coe
                                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3648
                                                     (coe
                                                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3640
                                                        (coe
                                                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                                        (coe v11)))
                                                  (coe
                                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                                               (coe
                                                  du_withI_324 (coe v14) (coe du_m_1046 (coe v5))))
                                            (coe d_stack_926 (coe v5)))
                                         (coe du_findFn_854 (coe v4) (coe v16)) (coe v15) (coe v8)
                                         (coe v13))
                                    (coe du_faultS_950 (coe v5))
                                    (coe
                                       du_codeEntry_1022
                                       (coe
                                          du_run_314 (coe v0)
                                          (coe
                                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3666
                                             (coe
                                                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3648
                                                (coe
                                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3640
                                                   (coe
                                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                                   (coe v11)))
                                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                                          (coe du_withI_324 (coe v14) (coe du_m_1046 (coe v5))))))
                               (coe du_faultS_950 (coe v5))
                               (coe du_gets_282 (coe du_e_1044 (coe v5)) (coe v12))))
                       (coe
                          (\ v14 ->
                             coe
                               C_vstate_928 (coe d_frame_916 (coe v5)) (coe d_blocks_918 (coe v5))
                               (coe d_code_920 (coe v5)) (coe d_env_922 (coe v5)) (coe v14)
                               (coe d_stack_926 (coe v5))))
                _ -> coe v9)
      C_jmp_156 v7 v8
        -> coe du_jumpS_974 (coe v1) (coe v5) (coe v7) (coe v8)
      C_brt_164 v7 v8 v9 v10 v11
        -> coe
             du_use_354 (coe du_e_1044 (coe v5)) (coe v7)
             (coe du_m_1046 (coe v5))
             (coe
                (\ v12 ->
                   coe
                     MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                     (\ v13 ->
                        coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v13)
                          (coe du_jumpS_974 (coe v1) (coe v5) (coe v8) (coe v9))
                          (coe du_jumpS_974 (coe v1) (coe v5) (coe v10) (coe v11)))
                     (coe du_faultS_950 (coe v5))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
                        (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v12)))))
             (coe
                (\ v12 ->
                   coe
                     C_vstate_928 (coe d_frame_916 (coe v5)) (coe d_blocks_918 (coe v5))
                     (coe d_code_920 (coe v5)) (coe d_env_922 (coe v5)) (coe v12)
                     (coe d_stack_926 (coe v5))))
      C_ret_166 v7
        -> coe
             du_retS_986 (coe v1) (coe v5) (coe d_stack_926 (coe v5))
             (coe du_gets_282 (coe du_e_1044 (coe v5)) (coe v7))
      C_leave_168
        -> coe
             C_vstate_928 (coe d_frame_916 (coe v5)) (coe d_blocks_918 (coe v5))
             (coe d_code_920 (coe v5)) (coe d_env_922 (coe v5))
             (coe
                C_mem_306
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1058
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1042
                      (coe d_loc_302 (coe du_m_1046 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1044
                      (coe d_loc_302 (coe du_m_1046 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1046
                      (coe d_loc_302 (coe du_m_1046 (coe v5))))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1050
                      (coe d_loc_302 (coe du_m_1046 (coe v5))))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1054
                      (coe d_loc_302 (coe du_m_1046 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1056
                      (coe d_loc_302 (coe du_m_1046 (coe v5)))))
                (coe d_alloc_304 (coe du_m_1046 (coe v5))))
             (coe d_stack_926 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.stepsS
d_stepsS_1108 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  [T_VFun_188] -> Integer -> T_VState_902 -> T_VState_902
d_stepsS_1108 ~v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_stepsS_1108 v1 v3 v4 v5 v6 v7 v8
du_stepsS_1108 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3664) ->
  (T_VFun_188 -> Integer) ->
  [T_VFun_188] -> Integer -> T_VState_902 -> T_VState_902
du_stepsS_1108 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      0 -> coe v6
      _ -> let v7 = subInt (coe v5) (coe (1 :: Integer)) in
           coe
             (coe
                du_stepsS_1108 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v7)
                (coe
                   du_stepS_1034 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe v6)))
