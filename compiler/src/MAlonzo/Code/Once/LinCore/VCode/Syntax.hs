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
    C_vfreec_130 AgdaAny AgdaAny Integer
-- Once.LinCore.VCode.Syntax.VCode
d_VCode_134 a0 a1 = ()
data T_VCode_134
  = C__'10814'__138 T_VIns_26 T_VCode_134 |
    C_jmp_142 Integer [AgdaAny] |
    C_brt_150 AgdaAny Integer [AgdaAny] Integer [AgdaAny] |
    C_ret_152 [AgdaAny] | C_leave_154
-- Once.LinCore.VCode.Syntax.VBlock
d_VBlock_158 a0 a1 = ()
data T_VBlock_158 = C_vblock_170 [AgdaAny] T_VCode_134
-- Once.LinCore.VCode.Syntax.VBlock.params
d_params_166 :: T_VBlock_158 -> [AgdaAny]
d_params_166 v0
  = case coe v0 of
      C_vblock_170 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VBlock.body
d_body_168 :: T_VBlock_158 -> T_VCode_134
d_body_168 v0
  = case coe v0 of
      C_vblock_170 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun
d_VFun_174 a0 a1 = ()
data T_VFun_174
  = C_vfun_202 MAlonzo.Code.Once.CCC.Label.T_EntryId_22 Integer
               [AgdaAny] T_VCode_134 [T_VBlock_158] Integer
-- Once.LinCore.VCode.Syntax.VFun.name
d_name_190 ::
  T_VFun_174 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_190 v0
  = case coe v0 of
      C_vfun_202 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.frame
d_frame_192 :: T_VFun_174 -> Integer
d_frame_192 v0
  = case coe v0 of
      C_vfun_202 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.params
d_params_194 :: T_VFun_174 -> [AgdaAny]
d_params_194 v0
  = case coe v0 of
      C_vfun_202 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.entry
d_entry_196 :: T_VFun_174 -> T_VCode_134
d_entry_196 v0
  = case coe v0 of
      C_vfun_202 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.blocks
d_blocks_198 :: T_VFun_174 -> [T_VBlock_158]
d_blocks_198 v0
  = case coe v0 of
      C_vfun_202 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.retw
d_retw_200 :: T_VFun_174 -> Integer
d_retw_200 v0
  = case coe v0 of
      C_vfun_202 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.W
d_W_224 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  ()
d_W_224 = erased
-- Once.LinCore.VCode.Syntax.Step.Env
d_Env_226 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  ()
d_Env_226 = erased
-- Once.LinCore.VCode.Syntax.Step.set
d_set_228 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_set_228 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 v8
  = du_set_228 v3 v5 v6 v7 v8
du_set_228 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_set_228 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
         (coe v0 v4 v2))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3))
      (coe v1 v4)
-- Once.LinCore.VCode.Syntax.Step.sets
d_sets_238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_sets_238 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_sets_238 v3 v5 v6 v7
du_sets_238 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_238 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v1
      (:) v4 v5
        -> case coe v3 of
             [] -> coe v1
             (:) v6 v7
               -> coe
                    du_sets_238 (coe v0)
                    (coe du_set_228 (coe v0) (coe v1) (coe v4) (coe v6)) (coe v5)
                    (coe v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.gets
d_gets_258 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_gets_258 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_gets_258 v5 v6
du_gets_258 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_258 v0 v1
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
                  (coe du_gets_258 (coe v0) (coe v3)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v0 v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.Mem
d_Mem_272 a0 a1 a2 a3 a4 = ()
data T_Mem_272
  = C_mem_282 MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_966
              MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1306
-- Once.LinCore.VCode.Syntax.Step.Mem.loc
d_loc_278 ::
  T_Mem_272 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_966
d_loc_278 v0
  = case coe v0 of
      C_mem_282 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.Mem.alloc
d_alloc_280 ::
  T_Mem_272 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1306
d_alloc_280 v0
  = case coe v0 of
      C_mem_282 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.faultM
d_faultM_284 :: T_Mem_272 -> T_Mem_272
d_faultM_284 v0
  = case coe v0 of
      C_mem_282 v1 v2
        -> coe
             C_mem_282
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1002
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_986 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_988 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_990 (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_994 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_996 (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1000 (coe v1)))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.run
d_run_290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554 ->
  T_Mem_272 -> T_Mem_272
d_run_290 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_run_290 v1 v5 v6
du_run_290 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554 ->
  T_Mem_272 -> T_Mem_272
du_run_290 v0 v1 v2
  = case coe v2 of
      C_mem_282 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_gate'45'ok_1134 (coe v0)
                (coe v1) (coe v3) (coe v4))
             (coe
                C_mem_282
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6680
                      (coe v0) (coe v1) (coe v3) (coe v4)))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6680
                      (coe v0) (coe v1) (coe v3) (coe v4))))
             (coe
                C_mem_282
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1002
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_986 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_988 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_990 (coe v3))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_994 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_996 (coe v3))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1000 (coe v3)))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.withI
d_withI_300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_272 -> T_Mem_272
d_withI_300 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_withI_300 v5 v6
du_withI_300 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_272 -> T_Mem_272
du_withI_300 v0 v1
  = case coe v1 of
      C_mem_282 v2 v3
        -> coe
             C_mem_282
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1002
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeReg_184
                   (MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_986 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) v0)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_988 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_990 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_992 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_994 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_996 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_998 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1000 (coe v2)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.withO
d_withO_302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_272 -> T_Mem_272
d_withO_302 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_withO_302 v5 v6
du_withO_302 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_272 -> T_Mem_272
du_withO_302 v0 v1
  = case coe v1 of
      C_mem_282 v2 v3
        -> coe
             C_mem_282
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1002
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeReg_184
                   (MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_986 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) v0)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_988 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_990 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_992 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_994 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_996 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_998 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1000 (coe v2)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.outOf
d_outOf_316 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  T_Mem_272 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_316 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_outOf_316 v5
du_outOf_316 ::
  T_Mem_272 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_316 v0
  = case coe v0 of
      C_mem_282 v1 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_986 (coe v1))
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.named
d_named_320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_named_320 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_named_320 v3 v5 v6 v7
du_named_320 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_named_320 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         du_set_228 (coe v0) (coe v2) (coe v1) (coe du_outOf_316 (coe v3)))
      (coe v3)
-- Once.LinCore.VCode.Syntax.Step.use
d_use_330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_272 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_272 -> AgdaAny) -> AgdaAny
d_use_330 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10
  = du_use_330 v6 v7 v8 v9 v10
du_use_330 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_272 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_272 -> AgdaAny) -> AgdaAny
du_use_330 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 v3
      (coe
         v4
         (coe
            C_mem_282
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1002
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_986
                  (coe d_loc_278 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_988
                  (coe d_loc_278 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_990
                  (coe d_loc_278 (coe v2)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_994
                  (coe d_loc_278 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_996
                  (coe d_loc_278 (coe v2)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1000
                  (coe d_loc_278 (coe v2))))
            (coe d_alloc_280 (coe v2))))
      (coe v0 v1)
-- Once.LinCore.VCode.Syntax.Step.bufIn
d_bufIn_342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_272 -> T_Mem_272
d_bufIn_342 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_bufIn_342 v1 v5 v6 v7
du_bufIn_342 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_272 -> T_Mem_272
du_bufIn_342 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             du_bufIn_342 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
             (coe v5)
             (coe
                du_run_290 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3558
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3528 (coe v1)))
                (coe du_withO_302 (coe v4) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.bufOut
d_bufOut_356 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  Integer ->
  Integer -> T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bufOut_356 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_bufOut_356 v1 v5 v6 v7
du_bufOut_356 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer -> T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bufOut_356 v0 v1 v2 v3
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
                      du_outOf_316
                      (coe
                         du_run_290 (coe v0)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3556
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3538
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3528 (coe v1)))
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                         (coe v3)))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe
                         du_bufOut_356 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                         (coe v4)
                         (coe
                            du_run_290 (coe v0)
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3556
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3538
                                  (coe
                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3528
                                     (coe v1)))
                               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                            (coe v3)))))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      du_bufOut_356 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                      (coe v4)
                      (coe
                         du_run_290 (coe v0)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3556
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3538
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3528 (coe v1)))
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                         (coe v3)))))
-- Once.LinCore.VCode.Syntax.Step.Kind
d_Kind_372 a0 a1 a2 a3 a4 = ()
data T_Kind_372 = C_k'45'reg_374 | C_k'45'mem_376 | C_k'45'none_378
-- Once.LinCore.VCode.Syntax.Step.kind
d_kind_382 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_372
d_kind_382 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_kind_382 v6
du_kind_382 :: MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_372
du_kind_382 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94 -> coe C_k'45'none_378
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96 -> coe C_k'45'none_378
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98 -> coe C_k'45'reg_374
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100 -> coe C_k'45'reg_374
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v3 v4
        -> coe C_k'45'mem_376
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v3 v4
        -> coe C_k'45'mem_376
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.argM
d_argM_384 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  T_Kind_372 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_272 -> T_Mem_272
d_argM_384 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_argM_384 v1 v5 v6 v7
du_argM_384 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_372 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_272 -> T_Mem_272
du_argM_384 v0 v1 v2 v3
  = case coe v1 of
      C_k'45'reg_374
        -> case coe v2 of
             []
               -> coe
                    C_mem_282
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1002
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_986
                          (coe d_loc_278 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_988
                          (coe d_loc_278 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_990
                          (coe d_loc_278 (coe v3)))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_994
                          (coe d_loc_278 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_996
                          (coe d_loc_278 (coe v3)))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1000
                          (coe d_loc_278 (coe v3))))
                    (coe d_alloc_280 (coe v3))
             (:) v4 v5 -> coe du_withI_300 (coe v4) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_376
        -> coe
             du_run_290 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3556
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3536
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                du_run_290 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3556
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3540
                      (coe (0 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v3))
      C_k'45'none_378
        -> coe
             du_run_290 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3556
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3536
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                du_run_290 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3556
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3540
                      (coe (0 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.ansM
d_ansM_400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  T_Kind_372 -> Integer -> T_Mem_272 -> T_Mem_272
d_ansM_400 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_ansM_400 v1 v5 v6 v7
du_ansM_400 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_372 -> Integer -> T_Mem_272 -> T_Mem_272
du_ansM_400 v0 v1 v2 v3
  = case coe v1 of
      C_k'45'reg_374 -> coe v3
      C_k'45'mem_376
        -> coe
             du_run_290 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3556
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3540
                   (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe v3)
      C_k'45'none_378 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.ansOut
d_ansOut_414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  T_Kind_372 ->
  Integer ->
  Integer -> T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ansOut_414 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_ansOut_414 v1 v5 v6 v7 v8
du_ansOut_414 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_372 ->
  Integer ->
  Integer -> T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ansOut_414 v0 v1 v2 v3 v4
  = case coe v1 of
      C_k'45'reg_374
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe du_outOf_316 (coe v4))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v4)
      C_k'45'mem_376
        -> coe du_bufOut_356 (coe v0) (coe v2) (coe v3) (coe v4)
      C_k'45'none_378
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.opRun
d_opRun_434 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRun_434 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_opRun_434 v1 v5 v6 v7 v8
du_opRun_434 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opRun_434 v0 v1 v2 v3 v4
  = coe
      du_ansOut_414 (coe v0)
      (coe
         du_kind_382
         (coe
            MAlonzo.Code.Once.SigOp.Info.d_conB_122
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
      (coe MAlonzo.Code.Data.List.Base.du_length_268 v2) (coe v3)
      (coe
         du_run_290 (coe v0)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3566
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v1))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v1))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1)))
         (coe
            du_ansM_400 (coe v0)
            (coe
               du_kind_382
               (coe
                  MAlonzo.Code.Once.SigOp.Info.d_conB_122
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
            (coe
               du_argM_384 (coe v0)
               (coe
                  du_kind_382
                  (coe
                     MAlonzo.Code.Once.SigOp.Info.d_baseA_120
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
               (coe v2)
               (coe
                  du_bufIn_342 (coe v0) (coe (0 :: Integer)) (coe v2) (coe v4)))))
-- Once.LinCore.VCode.Syntax.Step.nzRun
d_nzRun_452 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_272 -> T_Mem_272
d_nzRun_452 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_nzRun_452 v1 v5 v6
du_nzRun_452 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_272 -> T_Mem_272
du_nzRun_452 v0 v1 v2
  = let v3
          = coe
              C_mem_282
              (coe
                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1002
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_986
                    (coe d_loc_278 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_988
                    (coe d_loc_278 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_990
                    (coe d_loc_278 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_994
                    (coe d_loc_278 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_996
                    (coe d_loc_278 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1000
                    (coe d_loc_278 (coe v2))))
              (coe d_alloc_280 (coe v2)) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v4 v5 v6
           -> case coe v5 of
                MAlonzo.Code.Once.Type.C_fits'45'int_26
                  -> coe
                       du_run_290 (coe v0)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3572
                          (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_800))
                       (coe
                          du_withO_302
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74
                             (coe MAlonzo.Code.Once.Spec.Type.C_Int_32) (coe v5) (coe v6))
                          (coe v2))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.VCode.Syntax.Step.zRun
d_zRun_462 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_272 -> T_Mem_272
d_zRun_462 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_zRun_462 v1 v5 v6
du_zRun_462 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_272 -> T_Mem_272
du_zRun_462 v0 v1 v2
  = coe
      du_run_290 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3572
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'z_802))
      (coe du_withO_302 (coe v1) (coe v2))
-- Once.LinCore.VCode.Syntax.Step.stepI
d_stepI_468 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_468 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_stepI_468 v1 v3 v4 v5 v6 v7
du_stepI_468 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_468 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      C_vmov_34 v6 v7
        -> coe
             du_use_330 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe du_set_228 (coe v1) (coe v4) (coe v6) (coe v8)) (coe v5)))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vld_42 v6 v7 v8
        -> coe
             du_use_330 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_named_320 (coe v1) (coe v6) (coe v4)
                     (coe
                        du_run_290 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3556
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3538
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3530
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v8)))
                           (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                        (coe du_withI_300 (coe v9) (coe v5)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vst_50 v6 v7 v8
        -> coe
             du_use_330 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_use_330 (coe v4) (coe v8) (coe v5)
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                             (coe
                                du_run_290 (coe v0)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3558
                                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                                   (coe
                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3530
                                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                      (coe v7)))
                                (coe
                                   du_withO_302 (coe v10) (coe du_withI_300 (coe v9) (coe v5))))))
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v10)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vaddr_58 v6 v7 v8
        -> coe
             du_use_330 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_named_320 (coe v1) (coe v6) (coe v4)
                     (coe
                        du_run_290 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3556
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3542
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v8))
                           (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                        (coe du_withI_300 (coe v9) (coe v5)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_valloc_64 v6 v7
        -> coe
             du_named_320 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_290 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3570
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7))
                (coe v5))
      C_vfree_70 v6 v7
        -> coe
             du_use_330 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe
                        du_run_290 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3576
                           (coe v7))
                        (coe du_withI_300 (coe v8) (coe v5)))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vlit_76 v6 v7 v8
        -> coe
             du_named_320 (coe v1) (coe v7) (coe v4)
             (coe du_run_290 (coe v0) (coe v2 v6 v8) (coe v5))
      C_vtag_82 v6 v7
        -> coe
             du_named_320 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_290 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3556
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3544 (coe v7))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v5))
      C_vcode_86 v6 v7
        -> coe
             du_named_320 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_290 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3556
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_3552 (coe v7))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v5))
      C_vop_94 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v9 ->
                coe
                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                  (coe
                     du_sets_238 (coe v1) (coe v4) (coe v8)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_opRun_434 (coe v0) (coe v6) (coe v9)
                           (coe MAlonzo.Code.Data.List.Base.du_length_268 v8) (coe v5))))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe
                        du_opRun_434 (coe v0) (coe v6) (coe v9)
                        (coe MAlonzo.Code.Data.List.Base.du_length_268 v8) (coe v5))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                (coe
                   C_mem_282
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1002
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_986
                         (coe d_loc_278 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_988
                         (coe d_loc_278 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_990
                         (coe d_loc_278 (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_994
                         (coe d_loc_278 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_996
                         (coe d_loc_278 (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1000
                         (coe d_loc_278 (coe v5))))
                   (coe d_alloc_280 (coe v5))))
             (coe du_gets_258 (coe v4) (coe v7))
      C_vnz_100 v6 v7
        -> coe
             du_use_330 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     du_named_320 (coe v1) (coe v6) (coe v4)
                     (coe du_nzRun_452 (coe v0) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vz_106 v6 v7
        -> coe
             du_use_330 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     du_named_320 (coe v1) (coe v6) (coe v4)
                     (coe du_zRun_462 (coe v0) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vcall_112 v6 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                C_mem_282
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1002
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_986
                      (coe d_loc_278 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_988
                      (coe d_loc_278 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_990
                      (coe d_loc_278 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_994
                      (coe d_loc_278 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_996
                      (coe d_loc_278 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1000
                      (coe d_loc_278 (coe v5))))
                (coe d_alloc_280 (coe v5)))
      C_vcallc_122 v6 v7 v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                C_mem_282
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1002
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_986
                      (coe d_loc_278 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_988
                      (coe d_loc_278 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_990
                      (coe d_loc_278 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_994
                      (coe d_loc_278 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_996
                      (coe d_loc_278 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1000
                      (coe d_loc_278 (coe v5))))
                (coe d_alloc_280 (coe v5)))
      C_vfreec_130 v6 v7 v8
        -> coe
             du_use_330 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_use_330 (coe v4) (coe v7) (coe v5)
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                             (coe
                                du_run_290 (coe v0)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3580
                                   (coe v8))
                                (coe
                                   du_withI_300 (coe v10) (coe du_withO_302 (coe v9) (coe v5))))))
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v10)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine._.Env
d_Env_666 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) -> ()
d_Env_666 = erased
-- Once.LinCore.VCode.Syntax.Machine._.Kind
d_Kind_668 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Syntax.Machine._.Mem
d_Mem_670 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Syntax.Machine._.W
d_W_674 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) -> ()
d_W_674 = erased
-- Once.LinCore.VCode.Syntax.Machine._.ansM
d_ansM_676 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  T_Kind_372 -> Integer -> T_Mem_272 -> T_Mem_272
d_ansM_676 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_ansM_676 v1
du_ansM_676 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_372 -> Integer -> T_Mem_272 -> T_Mem_272
du_ansM_676 v0 = coe du_ansM_400 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.ansOut
d_ansOut_678 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  T_Kind_372 ->
  Integer ->
  Integer -> T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ansOut_678 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_ansOut_678 v1
du_ansOut_678 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_372 ->
  Integer ->
  Integer -> T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ansOut_678 v0 = coe du_ansOut_414 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.argM
d_argM_680 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  T_Kind_372 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_272 -> T_Mem_272
d_argM_680 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_argM_680 v1
du_argM_680 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_372 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_272 -> T_Mem_272
du_argM_680 v0 = coe du_argM_384 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.bufIn
d_bufIn_682 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_272 -> T_Mem_272
d_bufIn_682 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_bufIn_682 v1
du_bufIn_682 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_272 -> T_Mem_272
du_bufIn_682 v0 = coe du_bufIn_342 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.bufOut
d_bufOut_684 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  Integer ->
  Integer -> T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bufOut_684 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_bufOut_684 v1
du_bufOut_684 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer -> T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bufOut_684 v0 = coe du_bufOut_356 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.faultM
d_faultM_686 :: T_Mem_272 -> T_Mem_272
d_faultM_686 = coe d_faultM_284
-- Once.LinCore.VCode.Syntax.Machine._.gets
d_gets_688 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_gets_688 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_gets_688
du_gets_688 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_688 = coe du_gets_258
-- Once.LinCore.VCode.Syntax.Machine._.kind
d_kind_696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_372
d_kind_696 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_kind_696
du_kind_696 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_372
du_kind_696 v0 v1 = coe du_kind_382 v1
-- Once.LinCore.VCode.Syntax.Machine._.named
d_named_700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_named_700 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_named_700 v3
du_named_700 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_named_700 v0 = coe du_named_320 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.nzRun
d_nzRun_702 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_272 -> T_Mem_272
d_nzRun_702 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_nzRun_702 v1
du_nzRun_702 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_272 -> T_Mem_272
du_nzRun_702 v0 = coe du_nzRun_452 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.opRun
d_opRun_704 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRun_704 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_opRun_704 v1
du_opRun_704 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opRun_704 v0 = coe du_opRun_434 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.outOf
d_outOf_706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  T_Mem_272 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_706 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_outOf_706
du_outOf_706 ::
  T_Mem_272 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_706 = coe du_outOf_316
-- Once.LinCore.VCode.Syntax.Machine._.run
d_run_708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554 ->
  T_Mem_272 -> T_Mem_272
d_run_708 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_run_708 v1
du_run_708 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554 ->
  T_Mem_272 -> T_Mem_272
du_run_708 v0 = coe du_run_290 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.set
d_set_710 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_set_710 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_set_710 v3
du_set_710 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_set_710 v0 = coe du_set_228 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.sets
d_sets_712 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_sets_712 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_sets_712 v3
du_sets_712 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_712 v0 = coe du_sets_238 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.stepI
d_stepI_714 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_714 ~v0 v1 ~v2 v3 v4 ~v5 = du_stepI_714 v1 v3 v4
du_stepI_714 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_272 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_714 v0 v1 v2 = coe du_stepI_468 (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Syntax.Machine._.use
d_use_716 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_272 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_272 -> AgdaAny) -> AgdaAny
d_use_716 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_use_716
du_use_716 ::
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_272 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_272 -> AgdaAny) -> AgdaAny
du_use_716 v0 v1 v2 v3 v4 v5 = coe du_use_330 v1 v2 v3 v4 v5
-- Once.LinCore.VCode.Syntax.Machine._.withI
d_withI_718 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_272 -> T_Mem_272
d_withI_718 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_withI_718
du_withI_718 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_272 -> T_Mem_272
du_withI_718 = coe du_withI_300
-- Once.LinCore.VCode.Syntax.Machine._.withO
d_withO_720 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_272 -> T_Mem_272
d_withO_720 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_withO_720
du_withO_720 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_272 -> T_Mem_272
du_withO_720 = coe du_withO_302
-- Once.LinCore.VCode.Syntax.Machine._.zRun
d_zRun_722 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_272 -> T_Mem_272
d_zRun_722 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_zRun_722 v1
du_zRun_722 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_272 -> T_Mem_272
du_zRun_722 v0 = coe du_zRun_462 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.Mem.alloc
d_alloc_734 ::
  T_Mem_272 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1306
d_alloc_734 v0 = coe d_alloc_280 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.Mem.loc
d_loc_736 ::
  T_Mem_272 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_966
d_loc_736 v0 = coe d_loc_278 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine.VProg
d_VProg_752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) -> ()
d_VProg_752 = erased
-- Once.LinCore.VCode.Syntax.Machine.findFn
d_findFn_754 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  [T_VFun_174] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe T_VFun_174
d_findFn_754 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_findFn_754 v6 v7
du_findFn_754 ::
  [T_VFun_174] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe T_VFun_174
du_findFn_754 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
                (coe
                   MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94
                   (coe d_name_190 (coe v2)) (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             (coe du_findFn_754 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.blockAt
d_blockAt_764 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  [T_VBlock_158] -> Integer -> Maybe T_VBlock_158
d_blockAt_764 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_blockAt_764 v6 v7
du_blockAt_764 :: [T_VBlock_158] -> Integer -> Maybe T_VBlock_158
du_blockAt_764 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_blockAt_764 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp
d_Susp_778 a0 a1 a2 a3 a4 a5 = ()
data T_Susp_778
  = C_susp_800 Integer [T_VBlock_158]
               (AgdaAny ->
                Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
               T_VCode_134 [AgdaAny]
-- Once.LinCore.VCode.Syntax.Machine.Susp.sframe
d_sframe_790 :: T_Susp_778 -> Integer
d_sframe_790 v0
  = case coe v0 of
      C_susp_800 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.sblocks
d_sblocks_792 :: T_Susp_778 -> [T_VBlock_158]
d_sblocks_792 v0
  = case coe v0 of
      C_susp_800 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.senv
d_senv_794 ::
  T_Susp_778 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_senv_794 v0
  = case coe v0 of
      C_susp_800 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.scode
d_scode_796 :: T_Susp_778 -> T_VCode_134
d_scode_796 v0
  = case coe v0 of
      C_susp_800 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.sres
d_sres_798 :: T_Susp_778 -> [AgdaAny]
d_sres_798 v0
  = case coe v0 of
      C_susp_800 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState
d_VState_802 a0 a1 a2 a3 a4 a5 = ()
data T_VState_802
  = C_vstate_828 Integer [T_VBlock_158] T_VCode_134
                 (AgdaAny ->
                  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
                 T_Mem_272 [T_Susp_778]
-- Once.LinCore.VCode.Syntax.Machine.VState.frame
d_frame_816 :: T_VState_802 -> Integer
d_frame_816 v0
  = case coe v0 of
      C_vstate_828 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.blocks
d_blocks_818 :: T_VState_802 -> [T_VBlock_158]
d_blocks_818 v0
  = case coe v0 of
      C_vstate_828 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.code
d_code_820 :: T_VState_802 -> T_VCode_134
d_code_820 v0
  = case coe v0 of
      C_vstate_828 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.env
d_env_822 ::
  T_VState_802 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_822 v0
  = case coe v0 of
      C_vstate_828 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.vmem
d_vmem_824 :: T_VState_802 -> T_Mem_272
d_vmem_824 v0
  = case coe v0 of
      C_vstate_828 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.stack
d_stack_826 :: T_VState_802 -> [T_Susp_778]
d_stack_826 v0
  = case coe v0 of
      C_vstate_828 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.∅
d_'8709'_830 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_'8709'_830 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_'8709'_830
du_'8709'_830 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_'8709'_830 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Syntax.Machine.enterM
d_enterM_832 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) -> Integer -> T_Mem_272 -> T_Mem_272
d_enterM_832 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_enterM_832 v1 v6 v7
du_enterM_832 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_Mem_272 -> T_Mem_272
du_enterM_832 v0 v1 v2
  = case coe v2 of
      C_mem_282 v3 v4
        -> coe
             C_mem_282
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1002
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_986 (coe v3))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_clear'45'frame_1576 (coe v0)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_988 (coe v3))
                   (coe
                      MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_130 v0
                      (coe
                         MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_130 v0
                         (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1432
                            (coe v4))
                         (1 :: Integer))
                      v1)
                   (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_990 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_992 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_994 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_996 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_998 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1000 (coe v3)))
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_grow'45'frame_1706 (coe v0)
                (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_enter'45'call_1244 (coe v0)
                   (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.leaveM
d_leaveM_842 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) -> Integer -> T_Mem_272 -> T_Mem_272
d_leaveM_842 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_leaveM_842 v6 v7
du_leaveM_842 :: Integer -> T_Mem_272 -> T_Mem_272
du_leaveM_842 v0 v1
  = case coe v1 of
      C_mem_282 v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1436
                   (coe v3)))
             (coe
                C_mem_282 (coe v2)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_leave'45'frame_1260
                   (coe v3)))
             (coe
                C_mem_282
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1002
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_986 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_988 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_990 (coe v2))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_994 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_996 (coe v2))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1000 (coe v2)))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.faultS
d_faultS_850 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) -> T_VState_802 -> T_VState_802
d_faultS_850 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_faultS_850 v6
du_faultS_850 :: T_VState_802 -> T_VState_802
du_faultS_850 v0
  = coe
      C_vstate_828 (coe d_frame_816 (coe v0)) (coe d_blocks_818 (coe v0))
      (coe d_code_820 (coe v0)) (coe d_env_822 (coe v0))
      (coe
         C_mem_282
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1002
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_986
               (coe d_loc_278 (coe d_vmem_824 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_988
               (coe d_loc_278 (coe d_vmem_824 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_990
               (coe d_loc_278 (coe d_vmem_824 (coe v0))))
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_994
               (coe d_loc_278 (coe d_vmem_824 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_996
               (coe d_loc_278 (coe d_vmem_824 (coe v0))))
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1000
               (coe d_loc_278 (coe d_vmem_824 (coe v0)))))
         (coe d_alloc_280 (coe d_vmem_824 (coe v0))))
      (coe d_stack_826 (coe v0))
-- Once.LinCore.VCode.Syntax.Machine.callS
d_callS_854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  T_VState_802 ->
  Maybe T_VFun_174 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VCode_134 -> [AgdaAny] -> T_VState_802
d_callS_854 ~v0 v1 ~v2 v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_callS_854 v1 v3 v5 v6 v7 v8 v9 v10
du_callS_854 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (T_VFun_174 -> Integer) ->
  T_VState_802 ->
  Maybe T_VFun_174 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VCode_134 -> [AgdaAny] -> T_VState_802
du_callS_854 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             C_vstate_828 (coe v2 v8) (coe d_blocks_198 (coe v8))
             (coe d_entry_196 (coe v8))
             (coe
                du_sets_238 (coe v1) (\ v9 -> coe du_'8709'_830)
                (coe d_params_194 (coe v8)) (coe v5))
             (coe du_enterM_832 (coe v0) (coe v2 v8) (coe d_vmem_824 (coe v3)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   C_susp_800 (coe d_frame_816 (coe v3)) (coe d_blocks_818 (coe v3))
                   (coe d_env_822 (coe v3)) (coe v6) (coe v7))
                (coe d_stack_826 (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_faultS_850 (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.jumpS
d_jumpS_874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  T_VState_802 -> Integer -> [AgdaAny] -> T_VState_802
d_jumpS_874 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_jumpS_874 v3 v6 v7 v8
du_jumpS_874 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  T_VState_802 -> Integer -> [AgdaAny] -> T_VState_802
du_jumpS_874 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v4 ->
         coe
           MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
           (\ v5 ->
              coe
                C_vstate_828 (coe d_frame_816 (coe v1)) (coe d_blocks_818 (coe v1))
                (coe d_body_168 (coe v4))
                (coe
                   du_sets_238 (coe v0) (coe d_env_822 (coe v1))
                   (coe d_params_166 (coe v4)) (coe v5))
                (coe d_vmem_824 (coe v1)) (coe d_stack_826 (coe v1)))
           (coe du_faultS_850 (coe v1))
           (coe du_gets_258 (coe d_env_822 (coe v1)) (coe v3)))
      (coe du_faultS_850 (coe v1))
      (coe du_blockAt_764 (coe d_blocks_818 (coe v1)) (coe v2))
-- Once.LinCore.VCode.Syntax.Machine.retS
d_retS_886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  T_VState_802 ->
  [T_Susp_778] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VState_802
d_retS_886 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_retS_886 v3 v6 v7 v8
du_retS_886 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  T_VState_802 ->
  [T_Susp_778] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VState_802
du_retS_886 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe du_faultS_850 (coe v1)
      (:) v4 v5
        -> case coe v4 of
             C_susp_800 v6 v7 v8 v9 v10
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
                      -> coe
                           C_vstate_828 (coe v6) (coe v7) (coe v9)
                           (coe du_sets_238 (coe v0) (coe v8) (coe v10) (coe v11))
                           (coe
                              du_leaveM_842 (coe d_frame_816 (coe v1)) (coe d_vmem_824 (coe v1)))
                           (coe v5)
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                      -> coe du_faultS_850 (coe v1)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.codeEntry
d_codeEntry_922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  T_Mem_272 -> Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_codeEntry_922 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_codeEntry_922 v6
du_codeEntry_922 ::
  T_Mem_272 -> Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_codeEntry_922 v0 = coe du_codeOf_930 (coe du_outOf_316 (coe v0))
-- Once.LinCore.VCode.Syntax.Machine._.codeOf
d_codeOf_930 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  T_Mem_272 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_codeOf_930 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_codeOf_930 v7
du_codeOf_930 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_codeOf_930 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v2
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v2))
         _ -> coe v1)
-- Once.LinCore.VCode.Syntax.Machine.stepS
d_stepS_934 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  [T_VFun_174] -> T_VState_802 -> T_VState_802
d_stepS_934 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_stepS_934 v1 v3 v4 v5 v6 v7
du_stepS_934 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  [T_VFun_174] -> T_VState_802 -> T_VState_802
du_stepS_934 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_992
         (coe d_loc_278 (coe d_vmem_824 (coe v5))))
      (coe v5)
      (coe
         du_go_948 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe d_code_820 (coe v5)))
-- Once.LinCore.VCode.Syntax.Machine._.e
d_e_944 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  [T_VFun_174] ->
  T_VState_802 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_e_944 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_e_944 v7
du_e_944 ::
  T_VState_802 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_e_944 v0 = coe d_env_822 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.m
d_m_946 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  [T_VFun_174] -> T_VState_802 -> T_Mem_272
d_m_946 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_m_946 v7
du_m_946 :: T_VState_802 -> T_Mem_272
du_m_946 v0 = coe d_vmem_824 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.go
d_go_948 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  [T_VFun_174] -> T_VState_802 -> T_VCode_134 -> T_VState_802
d_go_948 ~v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_go_948 v1 v3 v4 v5 v6 v7 v8
du_go_948 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  [T_VFun_174] -> T_VState_802 -> T_VCode_134 -> T_VState_802
du_go_948 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      C__'10814'__138 v7 v8
        -> let v9
                 = coe
                     C_vstate_828 (coe d_frame_816 (coe v5)) (coe d_blocks_818 (coe v5))
                     (coe v8)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_stepI_468 (coe v0) (coe v1) (coe v2) (coe v7)
                           (coe du_e_944 (coe v5)) (coe du_m_946 (coe v5))))
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                        (coe
                           du_stepI_468 (coe v0) (coe v1) (coe v2) (coe v7)
                           (coe du_e_944 (coe v5)) (coe du_m_946 (coe v5))))
                     (coe d_stack_826 (coe v5)) in
           coe
             (case coe v7 of
                C_vcall_112 v10 v11 v12
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                       (\ v13 ->
                          coe
                            du_callS_854 (coe v0) (coe v1) (coe v3) (coe v5)
                            (coe
                               du_findFn_754 (coe v4)
                               (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v10)))
                            (coe v13) (coe v8) (coe v12))
                       (coe du_faultS_850 (coe v5))
                       (coe du_gets_258 (coe du_e_944 (coe v5)) (coe v11))
                C_vcallc_122 v10 v11 v12 v13
                  -> coe
                       du_use_330 (coe du_e_944 (coe v5)) (coe v10)
                       (coe du_m_946 (coe v5))
                       (coe
                          (\ v14 ->
                             coe
                               MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                               (\ v15 ->
                                  coe
                                    MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                                    (\ v16 ->
                                       coe
                                         du_callS_854 (coe v0) (coe v1) (coe v3)
                                         (coe
                                            C_vstate_828 (coe d_frame_816 (coe v5))
                                            (coe d_blocks_818 (coe v5)) (coe d_code_820 (coe v5))
                                            (coe d_env_822 (coe v5))
                                            (coe
                                               du_run_290 (coe v0)
                                               (coe
                                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3556
                                                  (coe
                                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3538
                                                     (coe
                                                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3530
                                                        (coe
                                                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                                        (coe v11)))
                                                  (coe
                                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                                               (coe du_withI_300 (coe v14) (coe du_m_946 (coe v5))))
                                            (coe d_stack_826 (coe v5)))
                                         (coe du_findFn_754 (coe v4) (coe v16)) (coe v15) (coe v8)
                                         (coe v13))
                                    (coe du_faultS_850 (coe v5))
                                    (coe
                                       du_codeEntry_922
                                       (coe
                                          du_run_290 (coe v0)
                                          (coe
                                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3556
                                             (coe
                                                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3538
                                                (coe
                                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3530
                                                   (coe
                                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                                   (coe v11)))
                                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                                          (coe du_withI_300 (coe v14) (coe du_m_946 (coe v5))))))
                               (coe du_faultS_850 (coe v5))
                               (coe du_gets_258 (coe du_e_944 (coe v5)) (coe v12))))
                       (coe
                          (\ v14 ->
                             coe
                               C_vstate_828 (coe d_frame_816 (coe v5)) (coe d_blocks_818 (coe v5))
                               (coe d_code_820 (coe v5)) (coe d_env_822 (coe v5)) (coe v14)
                               (coe d_stack_826 (coe v5))))
                _ -> coe v9)
      C_jmp_142 v7 v8
        -> coe du_jumpS_874 (coe v1) (coe v5) (coe v7) (coe v8)
      C_brt_150 v7 v8 v9 v10 v11
        -> coe
             du_use_330 (coe du_e_944 (coe v5)) (coe v7) (coe du_m_946 (coe v5))
             (coe
                (\ v12 ->
                   coe
                     MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                     (\ v13 ->
                        coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v13)
                          (coe du_jumpS_874 (coe v1) (coe v5) (coe v8) (coe v9))
                          (coe du_jumpS_874 (coe v1) (coe v5) (coe v10) (coe v11)))
                     (coe du_faultS_850 (coe v5))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_132
                        (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v12)))))
             (coe
                (\ v12 ->
                   coe
                     C_vstate_828 (coe d_frame_816 (coe v5)) (coe d_blocks_818 (coe v5))
                     (coe d_code_820 (coe v5)) (coe d_env_822 (coe v5)) (coe v12)
                     (coe d_stack_826 (coe v5))))
      C_ret_152 v7
        -> coe
             du_retS_886 (coe v1) (coe v5) (coe d_stack_826 (coe v5))
             (coe du_gets_258 (coe du_e_944 (coe v5)) (coe v7))
      C_leave_154
        -> coe
             C_vstate_828 (coe d_frame_816 (coe v5)) (coe d_blocks_818 (coe v5))
             (coe d_code_820 (coe v5)) (coe d_env_822 (coe v5))
             (coe
                C_mem_282
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1002
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_986
                      (coe d_loc_278 (coe du_m_946 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_988
                      (coe d_loc_278 (coe du_m_946 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_990
                      (coe d_loc_278 (coe du_m_946 (coe v5))))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_994
                      (coe d_loc_278 (coe du_m_946 (coe v5))))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_998
                      (coe d_loc_278 (coe du_m_946 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1000
                      (coe d_loc_278 (coe du_m_946 (coe v5)))))
                (coe d_alloc_280 (coe du_m_946 (coe v5))))
             (coe d_stack_826 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.stepsS
d_stepsS_1008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  [T_VFun_174] -> Integer -> T_VState_802 -> T_VState_802
d_stepsS_1008 ~v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_stepsS_1008 v1 v3 v4 v5 v6 v7 v8
du_stepsS_1008 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3554) ->
  (T_VFun_174 -> Integer) ->
  [T_VFun_174] -> Integer -> T_VState_802 -> T_VState_802
du_stepsS_1008 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      0 -> coe v6
      _ -> let v7 = subInt (coe v5) (coe (1 :: Integer)) in
           coe
             (coe
                du_stepsS_1008 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v7)
                (coe
                   du_stepS_934 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe v6)))
