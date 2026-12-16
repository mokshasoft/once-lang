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
    C_vpop_138 AgdaAny | C_vpushz_144 AgdaAny Integer |
    C_vtake_150 AgdaAny Integer | C_vgive_156 AgdaAny Integer |
    C_vbump_162 AgdaAny Integer
-- Once.LinCore.VCode.Syntax.VCode
d_VCode_166 a0 a1 = ()
data T_VCode_166
  = C__'10814'__170 T_VIns_26 T_VCode_166 |
    C_jmp_174 Integer [AgdaAny] |
    C_brt_182 AgdaAny Integer [AgdaAny] Integer [AgdaAny] |
    C_ret_184 [AgdaAny] | C_leave_186
-- Once.LinCore.VCode.Syntax.VBlock
d_VBlock_190 a0 a1 = ()
data T_VBlock_190 = C_vblock_202 [AgdaAny] T_VCode_166
-- Once.LinCore.VCode.Syntax.VBlock.params
d_params_198 :: T_VBlock_190 -> [AgdaAny]
d_params_198 v0
  = case coe v0 of
      C_vblock_202 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VBlock.body
d_body_200 :: T_VBlock_190 -> T_VCode_166
d_body_200 v0
  = case coe v0 of
      C_vblock_202 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun
d_VFun_206 a0 a1 = ()
data T_VFun_206
  = C_vfun_234 MAlonzo.Code.Once.CCC.Label.T_EntryId_22 Integer
               [AgdaAny] T_VCode_166 [T_VBlock_190] Integer
-- Once.LinCore.VCode.Syntax.VFun.name
d_name_222 ::
  T_VFun_206 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_222 v0
  = case coe v0 of
      C_vfun_234 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.frame
d_frame_224 :: T_VFun_206 -> Integer
d_frame_224 v0
  = case coe v0 of
      C_vfun_234 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.params
d_params_226 :: T_VFun_206 -> [AgdaAny]
d_params_226 v0
  = case coe v0 of
      C_vfun_234 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.entry
d_entry_228 :: T_VFun_206 -> T_VCode_166
d_entry_228 v0
  = case coe v0 of
      C_vfun_234 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.blocks
d_blocks_230 :: T_VFun_206 -> [T_VBlock_190]
d_blocks_230 v0
  = case coe v0 of
      C_vfun_234 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.retw
d_retw_232 :: T_VFun_206 -> Integer
d_retw_232 v0
  = case coe v0 of
      C_vfun_234 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.W
d_W_266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  ()
d_W_266 = erased
-- Once.LinCore.VCode.Syntax.Step.Env
d_Env_268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  ()
d_Env_268 = erased
-- Once.LinCore.VCode.Syntax.Step.set
d_set_270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_set_270 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 v8
  = du_set_270 v3 v5 v6 v7 v8
du_set_270 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_set_270 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
         (coe v0 v4 v2))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3))
      (coe v1 v4)
-- Once.LinCore.VCode.Syntax.Step.sets
d_sets_280 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_sets_280 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_sets_280 v3 v5 v6 v7
du_sets_280 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_280 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v1
      (:) v4 v5
        -> case coe v3 of
             [] -> coe v1
             (:) v6 v7
               -> coe
                    du_sets_280 (coe v0)
                    (coe du_set_270 (coe v0) (coe v1) (coe v4) (coe v6)) (coe v5)
                    (coe v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.gets
d_gets_300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_gets_300 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_gets_300 v5 v6
du_gets_300 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_300 v0 v1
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
                  (coe du_gets_300 (coe v0) (coe v3)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v0 v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.Mem
d_Mem_314 a0 a1 a2 a3 a4 = ()
data T_Mem_314
  = C_mem_324 MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034
              MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416
-- Once.LinCore.VCode.Syntax.Step.Mem.loc
d_loc_320 ::
  T_Mem_314 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034
d_loc_320 v0
  = case coe v0 of
      C_mem_324 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.Mem.alloc
d_alloc_322 ::
  T_Mem_314 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416
d_alloc_322 v0
  = case coe v0 of
      C_mem_324 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.faultM
d_faultM_326 :: T_Mem_314 -> T_Mem_314
d_faultM_326 v0
  = case coe v0 of
      C_mem_324 v1 v2
        -> coe
             C_mem_324
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058 (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064 (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068 (coe v1)))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.run
d_run_332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_Mem_314 -> T_Mem_314
d_run_332 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_run_332 v1 v5 v6
du_run_332 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_Mem_314 -> T_Mem_314
du_run_332 v0 v1 v2
  = case coe v2 of
      C_mem_324 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_gate'45'ok_1214 (coe v0)
                (coe v1) (coe v3) (coe v4))
             (coe
                C_mem_324
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6852
                      (coe v0) (coe v1) (coe v3) (coe v4)))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6852
                      (coe v0) (coe v1) (coe v3) (coe v4))))
             (coe
                C_mem_324
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058 (coe v3))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064 (coe v3))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068 (coe v3)))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.withI
d_withI_342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
d_withI_342 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_withI_342 v5 v6
du_withI_342 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
du_withI_342 v0 v1
  = case coe v1 of
      C_mem_324 v2 v3
        -> coe
             C_mem_324
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeReg_184
                   (MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) v0)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1060 (coe v2))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1066 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068 (coe v2)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.withO
d_withO_344 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
d_withO_344 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_withO_344 v5 v6
du_withO_344 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
du_withO_344 v0 v1
  = case coe v1 of
      C_mem_324 v2 v3
        -> coe
             C_mem_324
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeReg_184
                   (MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) v0)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1060 (coe v2))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1066 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068 (coe v2)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.outOf
d_outOf_358 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  T_Mem_314 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_358 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_outOf_358 v5
du_outOf_358 ::
  T_Mem_314 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_358 v0
  = case coe v0 of
      C_mem_324 v1 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v1))
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.named
d_named_362 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_named_362 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_named_362 v3 v5 v6 v7
du_named_362 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_named_362 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         du_set_270 (coe v0) (coe v2) (coe v1) (coe du_outOf_358 (coe v3)))
      (coe v3)
-- Once.LinCore.VCode.Syntax.Step.use
d_use_372 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_314 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_314 -> AgdaAny) -> AgdaAny
d_use_372 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10
  = du_use_372 v6 v7 v8 v9 v10
du_use_372 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_314 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_314 -> AgdaAny) -> AgdaAny
du_use_372 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 v3
      (coe
         v4
         (coe
            C_mem_324
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
                  (coe d_loc_320 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056
                  (coe d_loc_320 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
                  (coe d_loc_320 (coe v2)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062
                  (coe d_loc_320 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064
                  (coe d_loc_320 (coe v2)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068
                  (coe d_loc_320 (coe v2))))
            (coe d_alloc_322 (coe v2))))
      (coe v0 v1)
-- Once.LinCore.VCode.Syntax.Step.bufIn
d_bufIn_384 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_314 -> T_Mem_314
d_bufIn_384 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_bufIn_384 v1 v5 v6 v7
du_bufIn_384 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_314 -> T_Mem_314
du_bufIn_384 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             du_bufIn_384 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
             (coe v5)
             (coe
                du_run_332 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3680
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3650 (coe v1)))
                (coe du_withO_344 (coe v4) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.bufOut
d_bufOut_398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  Integer ->
  Integer -> T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bufOut_398 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_bufOut_398 v1 v5 v6 v7
du_bufOut_398 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer -> T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bufOut_398 v0 v1 v2 v3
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
                      du_outOf_358
                      (coe
                         du_run_332 (coe v0)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3678
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3660
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3650 (coe v1)))
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                         (coe v3)))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe
                         du_bufOut_398 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                         (coe v4)
                         (coe
                            du_run_332 (coe v0)
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3678
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3660
                                  (coe
                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3650
                                     (coe v1)))
                               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                            (coe v3)))))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      du_bufOut_398 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                      (coe v4)
                      (coe
                         du_run_332 (coe v0)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3678
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3660
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3650 (coe v1)))
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                         (coe v3)))))
-- Once.LinCore.VCode.Syntax.Step.Kind
d_Kind_414 a0 a1 a2 a3 a4 = ()
data T_Kind_414 = C_k'45'reg_416 | C_k'45'mem_418 | C_k'45'none_420
-- Once.LinCore.VCode.Syntax.Step.kind
d_kind_424 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_414
d_kind_424 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_kind_424 v6
du_kind_424 :: MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_414
du_kind_424 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94 -> coe C_k'45'none_420
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96 -> coe C_k'45'none_420
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98 -> coe C_k'45'reg_416
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100 -> coe C_k'45'reg_416
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v3 v4
        -> coe C_k'45'mem_418
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v3 v4
        -> coe C_k'45'mem_418
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.argM
d_argM_426 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  T_Kind_414 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_314 -> T_Mem_314
d_argM_426 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_argM_426 v1 v5 v6 v7
du_argM_426 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_414 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_314 -> T_Mem_314
du_argM_426 v0 v1 v2 v3
  = case coe v1 of
      C_k'45'reg_416
        -> case coe v2 of
             []
               -> coe
                    C_mem_324
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
                          (coe d_loc_320 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056
                          (coe d_loc_320 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
                          (coe d_loc_320 (coe v3)))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062
                          (coe d_loc_320 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064
                          (coe d_loc_320 (coe v3)))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068
                          (coe d_loc_320 (coe v3))))
                    (coe d_alloc_322 (coe v3))
             (:) v4 v5 -> coe du_withI_342 (coe v4) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_418
        -> coe
             du_run_332 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3678
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3658
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                du_run_332 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3678
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3662
                      (coe (0 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v3))
      C_k'45'none_420
        -> coe
             du_run_332 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3678
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3658
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                du_run_332 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3678
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3662
                      (coe (0 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.ansM
d_ansM_442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  T_Kind_414 -> Integer -> T_Mem_314 -> T_Mem_314
d_ansM_442 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_ansM_442 v1 v5 v6 v7
du_ansM_442 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_414 -> Integer -> T_Mem_314 -> T_Mem_314
du_ansM_442 v0 v1 v2 v3
  = case coe v1 of
      C_k'45'reg_416 -> coe v3
      C_k'45'mem_418
        -> coe
             du_run_332 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3678
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3662
                   (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe v3)
      C_k'45'none_420 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.ansOut
d_ansOut_456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  T_Kind_414 ->
  Integer ->
  Integer -> T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ansOut_456 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_ansOut_456 v1 v5 v6 v7 v8
du_ansOut_456 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_414 ->
  Integer ->
  Integer -> T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ansOut_456 v0 v1 v2 v3 v4
  = case coe v1 of
      C_k'45'reg_416
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe du_outOf_358 (coe v4))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v4)
      C_k'45'mem_418
        -> coe du_bufOut_398 (coe v0) (coe v2) (coe v3) (coe v4)
      C_k'45'none_420
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.opRun
d_opRun_476 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRun_476 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_opRun_476 v1 v5 v6 v7 v8
du_opRun_476 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opRun_476 v0 v1 v2 v3 v4
  = coe
      du_ansOut_456 (coe v0)
      (coe
         du_kind_424
         (coe
            MAlonzo.Code.Once.SigOp.Info.d_conB_122
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
      (coe MAlonzo.Code.Data.List.Base.du_length_268 v2) (coe v3)
      (coe
         du_run_332 (coe v0)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3688
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v1))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v1))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1)))
         (coe
            du_ansM_442 (coe v0)
            (coe
               du_kind_424
               (coe
                  MAlonzo.Code.Once.SigOp.Info.d_conB_122
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
            (coe
               du_argM_426 (coe v0)
               (coe
                  du_kind_424
                  (coe
                     MAlonzo.Code.Once.SigOp.Info.d_baseA_120
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
               (coe v2)
               (coe
                  du_bufIn_384 (coe v0) (coe (0 :: Integer)) (coe v2) (coe v4)))))
-- Once.LinCore.VCode.Syntax.Step.nzRun
d_nzRun_494 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
d_nzRun_494 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_nzRun_494 v1 v5 v6
du_nzRun_494 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
du_nzRun_494 v0 v1 v2
  = let v3
          = coe
              C_mem_324
              (coe
                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
                    (coe d_loc_320 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056
                    (coe d_loc_320 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
                    (coe d_loc_320 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062
                    (coe d_loc_320 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064
                    (coe d_loc_320 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068
                    (coe d_loc_320 (coe v2))))
              (coe d_alloc_322 (coe v2)) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v4 v5 v6
           -> case coe v5 of
                MAlonzo.Code.Once.Type.C_fits'45'int_26
                  -> coe
                       du_run_332 (coe v0)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3694
                          (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_844))
                       (coe
                          du_withO_344
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74
                             (coe MAlonzo.Code.Once.Spec.Type.C_Int_32) (coe v5) (coe v6))
                          (coe v2))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.VCode.Syntax.Step.zRun
d_zRun_504 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
d_zRun_504 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_zRun_504 v1 v5 v6
du_zRun_504 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
du_zRun_504 v0 v1 v2
  = coe
      du_run_332 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3694
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'z_846))
      (coe du_withO_344 (coe v1) (coe v2))
-- Once.LinCore.VCode.Syntax.Step.pushM
d_pushM_510 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
d_pushM_510 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_pushM_510 v1 v5 v6
du_pushM_510 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
du_pushM_510 v0 v1 v2
  = case coe v2 of
      C_mem_324 v3 v4
        -> coe
             C_mem_324
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_push'45'mem_2312 (coe v0)
                (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_enter'45'frame_1318 (coe v0)
                   (coe (1 :: Integer)) (coe v4))
                (coe v3))
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_enter'45'frame_1318 (coe v0)
                (coe (1 :: Integer)) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.pushIf
d_pushIf_518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
d_pushIf_518 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_pushIf_518 v1 v5 v6 v7
du_pushIf_518 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
du_pushIf_518 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> if coe v4
             then coe v3
             else (case coe v2 of
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
                       -> coe du_pushM_510 (coe v0) (coe v5) (coe v3)
                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                       -> coe
                            C_mem_324
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
                                  (coe d_loc_320 (coe v3)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056
                                  (coe d_loc_320 (coe v3)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
                                  (coe d_loc_320 (coe v3)))
                               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062
                                  (coe d_loc_320 (coe v3)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064
                                  (coe d_loc_320 (coe v3)))
                               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068
                                  (coe d_loc_320 (coe v3))))
                            (coe d_alloc_322 (coe v3))
                     _ -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             C_mem_324
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
                   (coe d_loc_320 (coe v3)))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056
                   (coe d_loc_320 (coe v3)))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
                   (coe d_loc_320 (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062
                   (coe d_loc_320 (coe v3)))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064
                   (coe d_loc_320 (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068
                   (coe d_loc_320 (coe v3))))
             (coe d_alloc_322 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.pushzM
d_pushzM_534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
d_pushzM_534 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_pushzM_534 v1 v5 v6 v7
du_pushzM_534 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
du_pushzM_534 v0 v1 v2 v3
  = coe
      du_pushIf_518 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.du_atWord_1172
            (coe d_loc_320 (coe v3)) (coe v1) (coe v2)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_atWord_1172
         (coe d_loc_320 (coe v3)) (coe v1) (coe v2))
      (coe v3)
-- Once.LinCore.VCode.Syntax.Step.popM
d_popM_544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  T_Mem_314 -> T_Mem_314
d_popM_544 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_popM_544 v5
du_popM_544 :: T_Mem_314 -> T_Mem_314
du_popM_544 v0
  = case coe v0 of
      C_mem_324 v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1550
                   (coe v2))
                (coe (1 :: Integer)))
             (coe
                C_mem_324
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_pop'45'mem_2358
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056 v1
                      (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1546
                         (coe v2))
                      (0 :: Integer))
                   v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_leave'45'frame_1340
                   (coe v2)))
             (coe
                C_mem_324
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v1))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056 (coe v1))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058 (coe v1))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062 (coe v1))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064 (coe v1))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068 (coe v1)))
                (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.stepI
d_stepI_550 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_550 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_stepI_550 v1 v3 v4 v5 v6 v7
du_stepI_550 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_550 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      C_vmov_34 v6 v7
        -> coe
             du_use_372 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe du_set_270 (coe v1) (coe v4) (coe v6) (coe v8)) (coe v5)))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vld_42 v6 v7 v8
        -> coe
             du_use_372 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_named_362 (coe v1) (coe v6) (coe v4)
                     (coe
                        du_run_332 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3678
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3660
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3652
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v8)))
                           (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                        (coe du_withI_342 (coe v9) (coe v5)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vst_50 v6 v7 v8
        -> coe
             du_use_372 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_use_372 (coe v4) (coe v8) (coe v5)
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                             (coe
                                du_run_332 (coe v0)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3680
                                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                                   (coe
                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3652
                                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                      (coe v7)))
                                (coe
                                   du_withO_344 (coe v10) (coe du_withI_342 (coe v9) (coe v5))))))
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v10)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vaddr_58 v6 v7 v8
        -> coe
             du_use_372 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_named_362 (coe v1) (coe v6) (coe v4)
                     (coe
                        du_run_332 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3678
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3664
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v8))
                           (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                        (coe du_withI_342 (coe v9) (coe v5)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_valloc_64 v6 v7
        -> coe
             du_named_362 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_332 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3692
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7))
                (coe v5))
      C_vfree_70 v6 v7
        -> coe
             du_use_372 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe
                        du_run_332 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3698
                           (coe v7))
                        (coe du_withI_342 (coe v8) (coe v5)))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vlit_76 v6 v7 v8
        -> coe
             du_named_362 (coe v1) (coe v7) (coe v4)
             (coe du_run_332 (coe v0) (coe v2 v6 v8) (coe v5))
      C_vtag_82 v6 v7
        -> coe
             du_named_362 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_332 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3678
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3666 (coe v7))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v5))
      C_vcode_86 v6 v7
        -> coe
             du_named_362 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_332 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3678
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_3674 (coe v7))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v5))
      C_vop_94 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v9 ->
                coe
                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                  (coe
                     du_sets_280 (coe v1) (coe v4) (coe v8)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_opRun_476 (coe v0) (coe v6) (coe v9)
                           (coe MAlonzo.Code.Data.List.Base.du_length_268 v8) (coe v5))))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe
                        du_opRun_476 (coe v0) (coe v6) (coe v9)
                        (coe MAlonzo.Code.Data.List.Base.du_length_268 v8) (coe v5))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                (coe
                   C_mem_324
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
                         (coe d_loc_320 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056
                         (coe d_loc_320 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
                         (coe d_loc_320 (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062
                         (coe d_loc_320 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064
                         (coe d_loc_320 (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068
                         (coe d_loc_320 (coe v5))))
                   (coe d_alloc_322 (coe v5))))
             (coe du_gets_300 (coe v4) (coe v7))
      C_vnz_100 v6 v7
        -> coe
             du_use_372 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     du_named_362 (coe v1) (coe v6) (coe v4)
                     (coe du_nzRun_494 (coe v0) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vz_106 v6 v7
        -> coe
             du_use_372 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     du_named_362 (coe v1) (coe v6) (coe v4)
                     (coe du_zRun_504 (coe v0) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vcall_112 v6 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                C_mem_324
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
                      (coe d_loc_320 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056
                      (coe d_loc_320 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
                      (coe d_loc_320 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062
                      (coe d_loc_320 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064
                      (coe d_loc_320 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068
                      (coe d_loc_320 (coe v5))))
                (coe d_alloc_322 (coe v5)))
      C_vcallc_122 v6 v7 v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                C_mem_324
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
                      (coe d_loc_320 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056
                      (coe d_loc_320 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
                      (coe d_loc_320 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062
                      (coe d_loc_320 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064
                      (coe d_loc_320 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068
                      (coe d_loc_320 (coe v5))))
                (coe d_alloc_322 (coe v5)))
      C_vfreec_130 v6 v7 v8
        -> coe
             du_use_372 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_use_372 (coe v4) (coe v7) (coe v5)
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                             (coe
                                du_run_332 (coe v0)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3702
                                   (coe v8))
                                (coe
                                   du_withI_342 (coe v10) (coe du_withO_344 (coe v9) (coe v5))))))
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v10)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vpush_134 v6
        -> coe
             du_use_372 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v7 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe du_pushM_510 (coe v0) (coe v7) (coe v5))))
             (coe
                (\ v7 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v7)))
      C_vpop_138 v6
        -> coe
             du_named_362 (coe v1) (coe v6) (coe v4) (coe du_popM_544 (coe v5))
      C_vpushz_144 v6 v7
        -> coe
             du_use_372 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe du_pushzM_534 (coe v0) (coe v7) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vtake_150 v6 v7
        -> coe
             du_named_362 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_332 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3704
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_858
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7)))
                (coe v5))
      C_vgive_156 v6 v7
        -> coe
             du_use_372 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe
                        du_run_332 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3704
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_860
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7)))
                        (coe du_withO_344 (coe v8) (coe v5)))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vbump_162 v6 v7
        -> coe
             du_named_362 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_332 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3704
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_862
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7)))
                (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine._.Env
d_Env_804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) -> ()
d_Env_804 = erased
-- Once.LinCore.VCode.Syntax.Machine._.Kind
d_Kind_806 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Syntax.Machine._.Mem
d_Mem_808 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Syntax.Machine._.W
d_W_812 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) -> ()
d_W_812 = erased
-- Once.LinCore.VCode.Syntax.Machine._.ansM
d_ansM_814 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  T_Kind_414 -> Integer -> T_Mem_314 -> T_Mem_314
d_ansM_814 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_ansM_814 v1
du_ansM_814 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_414 -> Integer -> T_Mem_314 -> T_Mem_314
du_ansM_814 v0 = coe du_ansM_442 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.ansOut
d_ansOut_816 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  T_Kind_414 ->
  Integer ->
  Integer -> T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ansOut_816 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_ansOut_816 v1
du_ansOut_816 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_414 ->
  Integer ->
  Integer -> T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ansOut_816 v0 = coe du_ansOut_456 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.argM
d_argM_818 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  T_Kind_414 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_314 -> T_Mem_314
d_argM_818 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_argM_818 v1
du_argM_818 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_414 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_314 -> T_Mem_314
du_argM_818 v0 = coe du_argM_426 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.bufIn
d_bufIn_820 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_314 -> T_Mem_314
d_bufIn_820 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_bufIn_820 v1
du_bufIn_820 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_314 -> T_Mem_314
du_bufIn_820 v0 = coe du_bufIn_384 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.bufOut
d_bufOut_822 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  Integer ->
  Integer -> T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bufOut_822 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_bufOut_822 v1
du_bufOut_822 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer -> T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bufOut_822 v0 = coe du_bufOut_398 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.faultM
d_faultM_824 :: T_Mem_314 -> T_Mem_314
d_faultM_824 = coe d_faultM_326
-- Once.LinCore.VCode.Syntax.Machine._.gets
d_gets_826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_gets_826 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_gets_826
du_gets_826 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_826 = coe du_gets_300
-- Once.LinCore.VCode.Syntax.Machine._.kind
d_kind_834 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_414
d_kind_834 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_kind_834
du_kind_834 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_414
du_kind_834 v0 v1 = coe du_kind_424 v1
-- Once.LinCore.VCode.Syntax.Machine._.named
d_named_838 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_named_838 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_named_838 v3
du_named_838 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_named_838 v0 = coe du_named_362 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.nzRun
d_nzRun_840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
d_nzRun_840 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_nzRun_840 v1
du_nzRun_840 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
du_nzRun_840 v0 = coe du_nzRun_494 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.opRun
d_opRun_842 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRun_842 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_opRun_842 v1
du_opRun_842 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opRun_842 v0 = coe du_opRun_476 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.outOf
d_outOf_844 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  T_Mem_314 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_844 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_outOf_844
du_outOf_844 ::
  T_Mem_314 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_844 = coe du_outOf_358
-- Once.LinCore.VCode.Syntax.Machine._.popM
d_popM_846 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) -> T_Mem_314 -> T_Mem_314
d_popM_846 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_popM_846
du_popM_846 :: T_Mem_314 -> T_Mem_314
du_popM_846 = coe du_popM_544
-- Once.LinCore.VCode.Syntax.Machine._.pushIf
d_pushIf_848 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
d_pushIf_848 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_pushIf_848 v1
du_pushIf_848 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
du_pushIf_848 v0 = coe du_pushIf_518 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.pushM
d_pushM_850 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
d_pushM_850 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_pushM_850 v1
du_pushM_850 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
du_pushM_850 v0 = coe du_pushM_510 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.pushzM
d_pushzM_852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
d_pushzM_852 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_pushzM_852 v1
du_pushzM_852 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
du_pushzM_852 v0 = coe du_pushzM_534 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.run
d_run_854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_Mem_314 -> T_Mem_314
d_run_854 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_run_854 v1
du_run_854 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676 ->
  T_Mem_314 -> T_Mem_314
du_run_854 v0 = coe du_run_332 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.set
d_set_856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_set_856 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_set_856 v3
du_set_856 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_set_856 v0 = coe du_set_270 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.sets
d_sets_858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_sets_858 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_sets_858 v3
du_sets_858 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_858 v0 = coe du_sets_280 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.stepI
d_stepI_860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_860 ~v0 v1 ~v2 v3 v4 ~v5 = du_stepI_860 v1 v3 v4
du_stepI_860 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_314 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_860 v0 v1 v2 = coe du_stepI_550 (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Syntax.Machine._.use
d_use_862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_314 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_314 -> AgdaAny) -> AgdaAny
d_use_862 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_use_862
du_use_862 ::
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_314 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_314 -> AgdaAny) -> AgdaAny
du_use_862 v0 v1 v2 v3 v4 v5 = coe du_use_372 v1 v2 v3 v4 v5
-- Once.LinCore.VCode.Syntax.Machine._.withI
d_withI_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
d_withI_864 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_withI_864
du_withI_864 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
du_withI_864 = coe du_withI_342
-- Once.LinCore.VCode.Syntax.Machine._.withO
d_withO_866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
d_withO_866 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_withO_866
du_withO_866 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
du_withO_866 = coe du_withO_344
-- Once.LinCore.VCode.Syntax.Machine._.zRun
d_zRun_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
d_zRun_868 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_zRun_868 v1
du_zRun_868 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_314 -> T_Mem_314
du_zRun_868 v0 = coe du_zRun_504 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.Mem.alloc
d_alloc_880 ::
  T_Mem_314 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1416
d_alloc_880 v0 = coe d_alloc_322 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.Mem.loc
d_loc_882 ::
  T_Mem_314 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1034
d_loc_882 v0 = coe d_loc_320 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine.VProg
d_VProg_898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) -> ()
d_VProg_898 = erased
-- Once.LinCore.VCode.Syntax.Machine.findFn
d_findFn_900 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  [T_VFun_206] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe T_VFun_206
d_findFn_900 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_findFn_900 v6 v7
du_findFn_900 ::
  [T_VFun_206] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe T_VFun_206
du_findFn_900 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
                (coe
                   MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94
                   (coe d_name_222 (coe v2)) (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             (coe du_findFn_900 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.blockAt
d_blockAt_910 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  [T_VBlock_190] -> Integer -> Maybe T_VBlock_190
d_blockAt_910 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_blockAt_910 v6 v7
du_blockAt_910 :: [T_VBlock_190] -> Integer -> Maybe T_VBlock_190
du_blockAt_910 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_blockAt_910 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp
d_Susp_924 a0 a1 a2 a3 a4 a5 = ()
data T_Susp_924
  = C_susp_946 Integer [T_VBlock_190]
               (AgdaAny ->
                Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
               T_VCode_166 [AgdaAny]
-- Once.LinCore.VCode.Syntax.Machine.Susp.sframe
d_sframe_936 :: T_Susp_924 -> Integer
d_sframe_936 v0
  = case coe v0 of
      C_susp_946 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.sblocks
d_sblocks_938 :: T_Susp_924 -> [T_VBlock_190]
d_sblocks_938 v0
  = case coe v0 of
      C_susp_946 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.senv
d_senv_940 ::
  T_Susp_924 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_senv_940 v0
  = case coe v0 of
      C_susp_946 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.scode
d_scode_942 :: T_Susp_924 -> T_VCode_166
d_scode_942 v0
  = case coe v0 of
      C_susp_946 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.sres
d_sres_944 :: T_Susp_924 -> [AgdaAny]
d_sres_944 v0
  = case coe v0 of
      C_susp_946 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState
d_VState_948 a0 a1 a2 a3 a4 a5 = ()
data T_VState_948
  = C_vstate_974 Integer [T_VBlock_190] T_VCode_166
                 (AgdaAny ->
                  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
                 T_Mem_314 [T_Susp_924]
-- Once.LinCore.VCode.Syntax.Machine.VState.frame
d_frame_962 :: T_VState_948 -> Integer
d_frame_962 v0
  = case coe v0 of
      C_vstate_974 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.blocks
d_blocks_964 :: T_VState_948 -> [T_VBlock_190]
d_blocks_964 v0
  = case coe v0 of
      C_vstate_974 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.code
d_code_966 :: T_VState_948 -> T_VCode_166
d_code_966 v0
  = case coe v0 of
      C_vstate_974 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.env
d_env_968 ::
  T_VState_948 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_968 v0
  = case coe v0 of
      C_vstate_974 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.vmem
d_vmem_970 :: T_VState_948 -> T_Mem_314
d_vmem_970 v0
  = case coe v0 of
      C_vstate_974 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.stack
d_stack_972 :: T_VState_948 -> [T_Susp_924]
d_stack_972 v0
  = case coe v0 of
      C_vstate_974 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.∅
d_'8709'_976 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_'8709'_976 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_'8709'_976
du_'8709'_976 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_'8709'_976 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Syntax.Machine.enterM
d_enterM_978 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) -> Integer -> T_Mem_314 -> T_Mem_314
d_enterM_978 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_enterM_978 v1 v6 v7
du_enterM_978 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_Mem_314 -> T_Mem_314
du_enterM_978 v0 v1 v2
  = case coe v2 of
      C_mem_324 v3 v4
        -> coe
             C_mem_324
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v3))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_clear'45'frame_1692 (coe v0)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056 (coe v3))
                   (coe
                      MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_136 v0
                      (coe
                         MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_136 v0
                         (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1546
                            (coe v4))
                         (1 :: Integer))
                      v1)
                   (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1060 (coe v3))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1066 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068 (coe v3)))
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_grow'45'frame_1786 (coe v0)
                (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_enter'45'call_1324 (coe v0)
                   (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.leaveM
d_leaveM_988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) -> Integer -> T_Mem_314 -> T_Mem_314
d_leaveM_988 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_leaveM_988 v6 v7
du_leaveM_988 :: Integer -> T_Mem_314 -> T_Mem_314
du_leaveM_988 v0 v1
  = case coe v1 of
      C_mem_324 v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1550
                   (coe v3)))
             (coe
                C_mem_324 (coe v2)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_leave'45'frame_1340
                   (coe v3)))
             (coe
                C_mem_324
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058 (coe v2))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064 (coe v2))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068 (coe v2)))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.faultS
d_faultS_996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) -> T_VState_948 -> T_VState_948
d_faultS_996 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_faultS_996 v6
du_faultS_996 :: T_VState_948 -> T_VState_948
du_faultS_996 v0
  = coe
      C_vstate_974 (coe d_frame_962 (coe v0)) (coe d_blocks_964 (coe v0))
      (coe d_code_966 (coe v0)) (coe d_env_968 (coe v0))
      (coe
         C_mem_324
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
               (coe d_loc_320 (coe d_vmem_970 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056
               (coe d_loc_320 (coe d_vmem_970 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
               (coe d_loc_320 (coe d_vmem_970 (coe v0))))
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062
               (coe d_loc_320 (coe d_vmem_970 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1064
               (coe d_loc_320 (coe d_vmem_970 (coe v0))))
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068
               (coe d_loc_320 (coe d_vmem_970 (coe v0)))))
         (coe d_alloc_322 (coe d_vmem_970 (coe v0))))
      (coe d_stack_972 (coe v0))
-- Once.LinCore.VCode.Syntax.Machine.callS
d_callS_1000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  T_VState_948 ->
  Maybe T_VFun_206 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VCode_166 -> [AgdaAny] -> T_VState_948
d_callS_1000 ~v0 v1 ~v2 v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_callS_1000 v1 v3 v5 v6 v7 v8 v9 v10
du_callS_1000 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (T_VFun_206 -> Integer) ->
  T_VState_948 ->
  Maybe T_VFun_206 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VCode_166 -> [AgdaAny] -> T_VState_948
du_callS_1000 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             C_vstate_974 (coe v2 v8) (coe d_blocks_230 (coe v8))
             (coe d_entry_228 (coe v8))
             (coe
                du_sets_280 (coe v1) (\ v9 -> coe du_'8709'_976)
                (coe d_params_226 (coe v8)) (coe v5))
             (coe du_enterM_978 (coe v0) (coe v2 v8) (coe d_vmem_970 (coe v3)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   C_susp_946 (coe d_frame_962 (coe v3)) (coe d_blocks_964 (coe v3))
                   (coe d_env_968 (coe v3)) (coe v6) (coe v7))
                (coe d_stack_972 (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_faultS_996 (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.jumpS
d_jumpS_1020 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  T_VState_948 -> Integer -> [AgdaAny] -> T_VState_948
d_jumpS_1020 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_jumpS_1020 v3 v6 v7 v8
du_jumpS_1020 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  T_VState_948 -> Integer -> [AgdaAny] -> T_VState_948
du_jumpS_1020 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v4 ->
         coe
           MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
           (\ v5 ->
              coe
                C_vstate_974 (coe d_frame_962 (coe v1)) (coe d_blocks_964 (coe v1))
                (coe d_body_200 (coe v4))
                (coe
                   du_sets_280 (coe v0) (coe d_env_968 (coe v1))
                   (coe d_params_198 (coe v4)) (coe v5))
                (coe d_vmem_970 (coe v1)) (coe d_stack_972 (coe v1)))
           (coe du_faultS_996 (coe v1))
           (coe du_gets_300 (coe d_env_968 (coe v1)) (coe v3)))
      (coe du_faultS_996 (coe v1))
      (coe du_blockAt_910 (coe d_blocks_964 (coe v1)) (coe v2))
-- Once.LinCore.VCode.Syntax.Machine.retS
d_retS_1032 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  T_VState_948 ->
  [T_Susp_924] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VState_948
d_retS_1032 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_retS_1032 v3 v6 v7 v8
du_retS_1032 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  T_VState_948 ->
  [T_Susp_924] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VState_948
du_retS_1032 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe du_faultS_996 (coe v1)
      (:) v4 v5
        -> case coe v4 of
             C_susp_946 v6 v7 v8 v9 v10
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
                      -> coe
                           C_vstate_974 (coe v6) (coe v7) (coe v9)
                           (coe du_sets_280 (coe v0) (coe v8) (coe v10) (coe v11))
                           (coe
                              du_leaveM_988 (coe d_frame_962 (coe v1)) (coe d_vmem_970 (coe v1)))
                           (coe v5)
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                      -> coe du_faultS_996 (coe v1)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.codeEntry
d_codeEntry_1068 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  T_Mem_314 -> Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_codeEntry_1068 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_codeEntry_1068 v6
du_codeEntry_1068 ::
  T_Mem_314 -> Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_codeEntry_1068 v0
  = coe du_codeOf_1076 (coe du_outOf_358 (coe v0))
-- Once.LinCore.VCode.Syntax.Machine._.codeOf
d_codeOf_1076 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  T_Mem_314 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_codeOf_1076 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_codeOf_1076 v7
du_codeOf_1076 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_codeOf_1076 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v2
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v2))
         _ -> coe v1)
-- Once.LinCore.VCode.Syntax.Machine.stepS
d_stepS_1080 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  [T_VFun_206] -> T_VState_948 -> T_VState_948
d_stepS_1080 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_stepS_1080 v1 v3 v4 v5 v6 v7
du_stepS_1080 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  [T_VFun_206] -> T_VState_948 -> T_VState_948
du_stepS_1080 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1060
         (coe d_loc_320 (coe d_vmem_970 (coe v5))))
      (coe v5)
      (coe
         du_go_1094 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe d_code_966 (coe v5)))
-- Once.LinCore.VCode.Syntax.Machine._.e
d_e_1090 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  [T_VFun_206] ->
  T_VState_948 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_e_1090 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_e_1090 v7
du_e_1090 ::
  T_VState_948 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_e_1090 v0 = coe d_env_968 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.m
d_m_1092 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  [T_VFun_206] -> T_VState_948 -> T_Mem_314
d_m_1092 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_m_1092 v7
du_m_1092 :: T_VState_948 -> T_Mem_314
du_m_1092 v0 = coe d_vmem_970 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.go
d_go_1094 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  [T_VFun_206] -> T_VState_948 -> T_VCode_166 -> T_VState_948
d_go_1094 ~v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_go_1094 v1 v3 v4 v5 v6 v7 v8
du_go_1094 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  [T_VFun_206] -> T_VState_948 -> T_VCode_166 -> T_VState_948
du_go_1094 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      C__'10814'__170 v7 v8
        -> let v9
                 = coe
                     C_vstate_974 (coe d_frame_962 (coe v5)) (coe d_blocks_964 (coe v5))
                     (coe v8)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_stepI_550 (coe v0) (coe v1) (coe v2) (coe v7)
                           (coe du_e_1090 (coe v5)) (coe du_m_1092 (coe v5))))
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                        (coe
                           du_stepI_550 (coe v0) (coe v1) (coe v2) (coe v7)
                           (coe du_e_1090 (coe v5)) (coe du_m_1092 (coe v5))))
                     (coe d_stack_972 (coe v5)) in
           coe
             (case coe v7 of
                C_vcall_112 v10 v11 v12
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                       (\ v13 ->
                          coe
                            du_callS_1000 (coe v0) (coe v1) (coe v3) (coe v5)
                            (coe
                               du_findFn_900 (coe v4)
                               (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v10)))
                            (coe v13) (coe v8) (coe v12))
                       (coe du_faultS_996 (coe v5))
                       (coe du_gets_300 (coe du_e_1090 (coe v5)) (coe v11))
                C_vcallc_122 v10 v11 v12 v13
                  -> coe
                       du_use_372 (coe du_e_1090 (coe v5)) (coe v10)
                       (coe du_m_1092 (coe v5))
                       (coe
                          (\ v14 ->
                             coe
                               MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                               (\ v15 ->
                                  coe
                                    MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                                    (\ v16 ->
                                       coe
                                         du_callS_1000 (coe v0) (coe v1) (coe v3)
                                         (coe
                                            C_vstate_974 (coe d_frame_962 (coe v5))
                                            (coe d_blocks_964 (coe v5)) (coe d_code_966 (coe v5))
                                            (coe d_env_968 (coe v5))
                                            (coe
                                               du_run_332 (coe v0)
                                               (coe
                                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3678
                                                  (coe
                                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3660
                                                     (coe
                                                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3652
                                                        (coe
                                                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                                        (coe v11)))
                                                  (coe
                                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                                               (coe
                                                  du_withI_342 (coe v14) (coe du_m_1092 (coe v5))))
                                            (coe d_stack_972 (coe v5)))
                                         (coe du_findFn_900 (coe v4) (coe v16)) (coe v15) (coe v8)
                                         (coe v13))
                                    (coe du_faultS_996 (coe v5))
                                    (coe
                                       du_codeEntry_1068
                                       (coe
                                          du_run_332 (coe v0)
                                          (coe
                                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3678
                                             (coe
                                                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3660
                                                (coe
                                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3652
                                                   (coe
                                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                                   (coe v11)))
                                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                                          (coe du_withI_342 (coe v14) (coe du_m_1092 (coe v5))))))
                               (coe du_faultS_996 (coe v5))
                               (coe du_gets_300 (coe du_e_1090 (coe v5)) (coe v12))))
                       (coe
                          (\ v14 ->
                             coe
                               C_vstate_974 (coe d_frame_962 (coe v5)) (coe d_blocks_964 (coe v5))
                               (coe d_code_966 (coe v5)) (coe d_env_968 (coe v5)) (coe v14)
                               (coe d_stack_972 (coe v5))))
                _ -> coe v9)
      C_jmp_174 v7 v8
        -> coe du_jumpS_1020 (coe v1) (coe v5) (coe v7) (coe v8)
      C_brt_182 v7 v8 v9 v10 v11
        -> coe
             du_use_372 (coe du_e_1090 (coe v5)) (coe v7)
             (coe du_m_1092 (coe v5))
             (coe
                (\ v12 ->
                   coe
                     MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                     (\ v13 ->
                        coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v13)
                          (coe du_jumpS_1020 (coe v1) (coe v5) (coe v8) (coe v9))
                          (coe du_jumpS_1020 (coe v1) (coe v5) (coe v10) (coe v11)))
                     (coe du_faultS_996 (coe v5))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
                        (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v12)))))
             (coe
                (\ v12 ->
                   coe
                     C_vstate_974 (coe d_frame_962 (coe v5)) (coe d_blocks_964 (coe v5))
                     (coe d_code_966 (coe v5)) (coe d_env_968 (coe v5)) (coe v12)
                     (coe d_stack_972 (coe v5))))
      C_ret_184 v7
        -> coe
             du_retS_1032 (coe v1) (coe v5) (coe d_stack_972 (coe v5))
             (coe du_gets_300 (coe du_e_1090 (coe v5)) (coe v7))
      C_leave_186
        -> coe
             C_vstate_974 (coe d_frame_962 (coe v5)) (coe d_blocks_964 (coe v5))
             (coe d_code_966 (coe v5)) (coe d_env_968 (coe v5))
             (coe
                C_mem_324
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1070
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1054
                      (coe d_loc_320 (coe du_m_1092 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1056
                      (coe d_loc_320 (coe du_m_1092 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1058
                      (coe d_loc_320 (coe du_m_1092 (coe v5))))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1062
                      (coe d_loc_320 (coe du_m_1092 (coe v5))))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1066
                      (coe d_loc_320 (coe du_m_1092 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1068
                      (coe d_loc_320 (coe du_m_1092 (coe v5)))))
                (coe d_alloc_322 (coe du_m_1092 (coe v5))))
             (coe d_stack_972 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.stepsS
d_stepsS_1154 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  [T_VFun_206] -> Integer -> T_VState_948 -> T_VState_948
d_stepsS_1154 ~v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_stepsS_1154 v1 v3 v4 v5 v6 v7 v8
du_stepsS_1154 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3676) ->
  (T_VFun_206 -> Integer) ->
  [T_VFun_206] -> Integer -> T_VState_948 -> T_VState_948
du_stepsS_1154 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      0 -> coe v6
      _ -> let v7 = subInt (coe v5) (coe (1 :: Integer)) in
           coe
             (coe
                du_stepsS_1154 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v7)
                (coe
                   du_stepS_1080 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe v6)))
