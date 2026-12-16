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
    C_vbump_162 AgdaAny Integer | C_vbumpt_168 AgdaAny Integer |
    C_vfits_170
-- Once.LinCore.VCode.Syntax.VCode
d_VCode_174 a0 a1 = ()
data T_VCode_174
  = C__'10814'__178 T_VIns_26 T_VCode_174 |
    C_jmp_182 Integer [AgdaAny] |
    C_brt_190 AgdaAny Integer [AgdaAny] Integer [AgdaAny] |
    C_ret_192 [AgdaAny] | C_leave_194
-- Once.LinCore.VCode.Syntax.VBlock
d_VBlock_198 a0 a1 = ()
data T_VBlock_198 = C_vblock_210 [AgdaAny] T_VCode_174
-- Once.LinCore.VCode.Syntax.VBlock.params
d_params_206 :: T_VBlock_198 -> [AgdaAny]
d_params_206 v0
  = case coe v0 of
      C_vblock_210 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VBlock.body
d_body_208 :: T_VBlock_198 -> T_VCode_174
d_body_208 v0
  = case coe v0 of
      C_vblock_210 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun
d_VFun_214 a0 a1 = ()
data T_VFun_214
  = C_vfun_242 MAlonzo.Code.Once.CCC.Label.T_EntryId_22 Integer
               [AgdaAny] T_VCode_174 [T_VBlock_198] Integer
-- Once.LinCore.VCode.Syntax.VFun.name
d_name_230 ::
  T_VFun_214 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_230 v0
  = case coe v0 of
      C_vfun_242 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.frame
d_frame_232 :: T_VFun_214 -> Integer
d_frame_232 v0
  = case coe v0 of
      C_vfun_242 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.params
d_params_234 :: T_VFun_214 -> [AgdaAny]
d_params_234 v0
  = case coe v0 of
      C_vfun_242 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.entry
d_entry_236 :: T_VFun_214 -> T_VCode_174
d_entry_236 v0
  = case coe v0 of
      C_vfun_242 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.blocks
d_blocks_238 :: T_VFun_214 -> [T_VBlock_198]
d_blocks_238 v0
  = case coe v0 of
      C_vfun_242 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.retw
d_retw_240 :: T_VFun_214 -> Integer
d_retw_240 v0
  = case coe v0 of
      C_vfun_242 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.W
d_W_274 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  ()
d_W_274 = erased
-- Once.LinCore.VCode.Syntax.Step.Env
d_Env_276 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  ()
d_Env_276 = erased
-- Once.LinCore.VCode.Syntax.Step.set
d_set_278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_set_278 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 v8
  = du_set_278 v3 v5 v6 v7 v8
du_set_278 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_set_278 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
         (coe v0 v4 v2))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3))
      (coe v1 v4)
-- Once.LinCore.VCode.Syntax.Step.sets
d_sets_288 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_sets_288 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_sets_288 v3 v5 v6 v7
du_sets_288 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_288 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v1
      (:) v4 v5
        -> case coe v3 of
             [] -> coe v1
             (:) v6 v7
               -> coe
                    du_sets_288 (coe v0)
                    (coe du_set_278 (coe v0) (coe v1) (coe v4) (coe v6)) (coe v5)
                    (coe v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.gets
d_gets_308 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_gets_308 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_gets_308 v5 v6
du_gets_308 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_308 v0 v1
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
                  (coe du_gets_308 (coe v0) (coe v3)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v0 v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.Mem
d_Mem_322 a0 a1 a2 a3 a4 = ()
data T_Mem_322
  = C_mem_332 MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1038
              MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1420
-- Once.LinCore.VCode.Syntax.Step.Mem.loc
d_loc_328 ::
  T_Mem_322 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1038
d_loc_328 v0
  = case coe v0 of
      C_mem_332 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.Mem.alloc
d_alloc_330 ::
  T_Mem_322 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1420
d_alloc_330 v0
  = case coe v0 of
      C_mem_332 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.faultM
d_faultM_334 :: T_Mem_322 -> T_Mem_322
d_faultM_334 v0
  = case coe v0 of
      C_mem_332 v1 v2
        -> coe
             C_mem_332
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1074
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1058 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1060 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1062 (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1066 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1068 (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1072 (coe v1)))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.run
d_run_340 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680 ->
  T_Mem_322 -> T_Mem_322
d_run_340 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_run_340 v1 v5 v6
du_run_340 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680 ->
  T_Mem_322 -> T_Mem_322
du_run_340 v0 v1 v2
  = case coe v2 of
      C_mem_332 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_gate'45'ok_1226 (coe v0)
                (coe v1) (coe v3) (coe v4))
             (coe
                C_mem_332
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6856
                      (coe v0) (coe v1) (coe v3) (coe v4)))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6856
                      (coe v0) (coe v1) (coe v3) (coe v4))))
             (coe
                C_mem_332
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1074
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1058 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1060 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1062 (coe v3))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1066 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1068 (coe v3))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1072 (coe v3)))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.withI
d_withI_350 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
d_withI_350 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_withI_350 v5 v6
du_withI_350 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
du_withI_350 v0 v1
  = case coe v1 of
      C_mem_332 v2 v3
        -> coe
             C_mem_332
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1074
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeReg_184
                   (MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1058 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) v0)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1060 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1062 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1064 (coe v2))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1066 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1068 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1070 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1072 (coe v2)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.withO
d_withO_352 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
d_withO_352 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_withO_352 v5 v6
du_withO_352 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
du_withO_352 v0 v1
  = case coe v1 of
      C_mem_332 v2 v3
        -> coe
             C_mem_332
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1074
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeReg_184
                   (MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1058 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) v0)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1060 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1062 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1064 (coe v2))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1066 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1068 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1070 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1072 (coe v2)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.outOf
d_outOf_366 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  T_Mem_322 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_366 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_outOf_366 v5
du_outOf_366 ::
  T_Mem_322 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_366 v0
  = case coe v0 of
      C_mem_332 v1 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1058 (coe v1))
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.named
d_named_370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_named_370 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_named_370 v3 v5 v6 v7
du_named_370 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_named_370 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         du_set_278 (coe v0) (coe v2) (coe v1) (coe du_outOf_366 (coe v3)))
      (coe v3)
-- Once.LinCore.VCode.Syntax.Step.use
d_use_380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_322 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_322 -> AgdaAny) -> AgdaAny
d_use_380 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10
  = du_use_380 v6 v7 v8 v9 v10
du_use_380 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_322 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_322 -> AgdaAny) -> AgdaAny
du_use_380 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 v3
      (coe
         v4
         (coe
            C_mem_332
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1074
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1058
                  (coe d_loc_328 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1060
                  (coe d_loc_328 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1062
                  (coe d_loc_328 (coe v2)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1066
                  (coe d_loc_328 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1068
                  (coe d_loc_328 (coe v2)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1072
                  (coe d_loc_328 (coe v2))))
            (coe d_alloc_330 (coe v2))))
      (coe v0 v1)
-- Once.LinCore.VCode.Syntax.Step.bufIn
d_bufIn_392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_322 -> T_Mem_322
d_bufIn_392 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_bufIn_392 v1 v5 v6 v7
du_bufIn_392 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_322 -> T_Mem_322
du_bufIn_392 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             du_bufIn_392 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
             (coe v5)
             (coe
                du_run_340 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3684
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3654 (coe v1)))
                (coe du_withO_352 (coe v4) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.bufOut
d_bufOut_406 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  Integer ->
  Integer -> T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bufOut_406 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_bufOut_406 v1 v5 v6 v7
du_bufOut_406 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer -> T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bufOut_406 v0 v1 v2 v3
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
                      du_outOf_366
                      (coe
                         du_run_340 (coe v0)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3682
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3664
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3654 (coe v1)))
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                         (coe v3)))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe
                         du_bufOut_406 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                         (coe v4)
                         (coe
                            du_run_340 (coe v0)
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3682
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3664
                                  (coe
                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3654
                                     (coe v1)))
                               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                            (coe v3)))))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      du_bufOut_406 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                      (coe v4)
                      (coe
                         du_run_340 (coe v0)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3682
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3664
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3654 (coe v1)))
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                         (coe v3)))))
-- Once.LinCore.VCode.Syntax.Step.Kind
d_Kind_422 a0 a1 a2 a3 a4 = ()
data T_Kind_422 = C_k'45'reg_424 | C_k'45'mem_426 | C_k'45'none_428
-- Once.LinCore.VCode.Syntax.Step.kind
d_kind_432 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_422
d_kind_432 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_kind_432 v6
du_kind_432 :: MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_422
du_kind_432 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94 -> coe C_k'45'none_428
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96 -> coe C_k'45'none_428
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98 -> coe C_k'45'reg_424
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100 -> coe C_k'45'reg_424
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v3 v4
        -> coe C_k'45'mem_426
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v3 v4
        -> coe C_k'45'mem_426
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.argM
d_argM_434 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  T_Kind_422 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_322 -> T_Mem_322
d_argM_434 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_argM_434 v1 v5 v6 v7
du_argM_434 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_422 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_322 -> T_Mem_322
du_argM_434 v0 v1 v2 v3
  = case coe v1 of
      C_k'45'reg_424
        -> case coe v2 of
             []
               -> coe
                    C_mem_332
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1074
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1058
                          (coe d_loc_328 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1060
                          (coe d_loc_328 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1062
                          (coe d_loc_328 (coe v3)))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1066
                          (coe d_loc_328 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1068
                          (coe d_loc_328 (coe v3)))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1072
                          (coe d_loc_328 (coe v3))))
                    (coe d_alloc_330 (coe v3))
             (:) v4 v5 -> coe du_withI_350 (coe v4) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_426
        -> coe
             du_run_340 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3682
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3662
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                du_run_340 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3682
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3666
                      (coe (0 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v3))
      C_k'45'none_428
        -> coe
             du_run_340 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3682
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3662
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                du_run_340 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3682
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3666
                      (coe (0 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.ansM
d_ansM_450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  T_Kind_422 -> Integer -> T_Mem_322 -> T_Mem_322
d_ansM_450 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_ansM_450 v1 v5 v6 v7
du_ansM_450 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_422 -> Integer -> T_Mem_322 -> T_Mem_322
du_ansM_450 v0 v1 v2 v3
  = case coe v1 of
      C_k'45'reg_424 -> coe v3
      C_k'45'mem_426
        -> coe
             du_run_340 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3682
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3666
                   (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe v3)
      C_k'45'none_428 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.ansOut
d_ansOut_464 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  T_Kind_422 ->
  Integer ->
  Integer -> T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ansOut_464 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_ansOut_464 v1 v5 v6 v7 v8
du_ansOut_464 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_422 ->
  Integer ->
  Integer -> T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ansOut_464 v0 v1 v2 v3 v4
  = case coe v1 of
      C_k'45'reg_424
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe du_outOf_366 (coe v4))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v4)
      C_k'45'mem_426
        -> coe du_bufOut_406 (coe v0) (coe v2) (coe v3) (coe v4)
      C_k'45'none_428
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.opRun
d_opRun_484 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRun_484 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_opRun_484 v1 v5 v6 v7 v8
du_opRun_484 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opRun_484 v0 v1 v2 v3 v4
  = coe
      du_ansOut_464 (coe v0)
      (coe
         du_kind_432
         (coe
            MAlonzo.Code.Once.SigOp.Info.d_conB_122
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
      (coe MAlonzo.Code.Data.List.Base.du_length_268 v2) (coe v3)
      (coe
         du_run_340 (coe v0)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3692
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v1))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v1))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1)))
         (coe
            du_ansM_450 (coe v0)
            (coe
               du_kind_432
               (coe
                  MAlonzo.Code.Once.SigOp.Info.d_conB_122
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
            (coe
               du_argM_434 (coe v0)
               (coe
                  du_kind_432
                  (coe
                     MAlonzo.Code.Once.SigOp.Info.d_baseA_120
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
               (coe v2)
               (coe
                  du_bufIn_392 (coe v0) (coe (0 :: Integer)) (coe v2) (coe v4)))))
-- Once.LinCore.VCode.Syntax.Step.nzRun
d_nzRun_502 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
d_nzRun_502 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_nzRun_502 v1 v5 v6
du_nzRun_502 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
du_nzRun_502 v0 v1 v2
  = let v3
          = coe
              C_mem_332
              (coe
                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1074
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1058
                    (coe d_loc_328 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1060
                    (coe d_loc_328 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1062
                    (coe d_loc_328 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1066
                    (coe d_loc_328 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1068
                    (coe d_loc_328 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1072
                    (coe d_loc_328 (coe v2))))
              (coe d_alloc_330 (coe v2)) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v4 v5 v6
           -> case coe v5 of
                MAlonzo.Code.Once.Type.C_fits'45'int_26
                  -> coe
                       du_run_340 (coe v0)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3698
                          (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_844))
                       (coe
                          du_withO_352
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74
                             (coe MAlonzo.Code.Once.Spec.Type.C_Int_32) (coe v5) (coe v6))
                          (coe v2))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.VCode.Syntax.Step.zRun
d_zRun_512 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
d_zRun_512 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_zRun_512 v1 v5 v6
du_zRun_512 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
du_zRun_512 v0 v1 v2
  = coe
      du_run_340 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3698
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'z_846))
      (coe du_withO_352 (coe v1) (coe v2))
-- Once.LinCore.VCode.Syntax.Step.pushM
d_pushM_518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
d_pushM_518 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_pushM_518 v1 v5 v6
du_pushM_518 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
du_pushM_518 v0 v1 v2
  = case coe v2 of
      C_mem_332 v3 v4
        -> coe
             C_mem_332
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_push'45'mem_2324 (coe v0)
                (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_enter'45'frame_1330 (coe v0)
                   (coe (1 :: Integer)) (coe v4))
                (coe v3))
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_enter'45'frame_1330 (coe v0)
                (coe (1 :: Integer)) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.pushIf
d_pushIf_526 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
d_pushIf_526 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_pushIf_526 v1 v5 v6 v7
du_pushIf_526 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
du_pushIf_526 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> if coe v4
             then coe v3
             else (case coe v2 of
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
                       -> coe du_pushM_518 (coe v0) (coe v5) (coe v3)
                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                       -> coe
                            C_mem_332
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1074
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1058
                                  (coe d_loc_328 (coe v3)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1060
                                  (coe d_loc_328 (coe v3)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1062
                                  (coe d_loc_328 (coe v3)))
                               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1066
                                  (coe d_loc_328 (coe v3)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1068
                                  (coe d_loc_328 (coe v3)))
                               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1072
                                  (coe d_loc_328 (coe v3))))
                            (coe d_alloc_330 (coe v3))
                     _ -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             C_mem_332
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1074
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1058
                   (coe d_loc_328 (coe v3)))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1060
                   (coe d_loc_328 (coe v3)))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1062
                   (coe d_loc_328 (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1066
                   (coe d_loc_328 (coe v3)))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1068
                   (coe d_loc_328 (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1072
                   (coe d_loc_328 (coe v3))))
             (coe d_alloc_330 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.pushzM
d_pushzM_542 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
d_pushzM_542 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_pushzM_542 v1 v5 v6 v7
du_pushzM_542 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
du_pushzM_542 v0 v1 v2 v3
  = coe
      du_pushIf_526 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.du_atWord_1176
            (coe d_loc_328 (coe v3)) (coe v1) (coe v2)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_atWord_1176
         (coe d_loc_328 (coe v3)) (coe v1) (coe v2))
      (coe v3)
-- Once.LinCore.VCode.Syntax.Step.popM
d_popM_552 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  T_Mem_322 -> T_Mem_322
d_popM_552 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_popM_552 v5
du_popM_552 :: T_Mem_322 -> T_Mem_322
du_popM_552 v0
  = case coe v0 of
      C_mem_332 v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1554
                   (coe v2))
                (coe (1 :: Integer)))
             (coe
                C_mem_332
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_pop'45'mem_2370
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1060 v1
                      (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1550
                         (coe v2))
                      (0 :: Integer))
                   v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_leave'45'frame_1352
                   (coe v2)))
             (coe
                C_mem_332
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1074
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1058 (coe v1))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1060 (coe v1))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1062 (coe v1))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1066 (coe v1))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1068 (coe v1))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1072 (coe v1)))
                (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.stepI
d_stepI_558 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_558 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_stepI_558 v1 v3 v4 v5 v6 v7
du_stepI_558 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_558 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      C_vmov_34 v6 v7
        -> coe
             du_use_380 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe du_set_278 (coe v1) (coe v4) (coe v6) (coe v8)) (coe v5)))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vld_42 v6 v7 v8
        -> coe
             du_use_380 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_named_370 (coe v1) (coe v6) (coe v4)
                     (coe
                        du_run_340 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3682
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3664
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3656
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v8)))
                           (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                        (coe du_withI_350 (coe v9) (coe v5)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vst_50 v6 v7 v8
        -> coe
             du_use_380 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_use_380 (coe v4) (coe v8) (coe v5)
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                             (coe
                                du_run_340 (coe v0)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3684
                                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                                   (coe
                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3656
                                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                      (coe v7)))
                                (coe
                                   du_withO_352 (coe v10) (coe du_withI_350 (coe v9) (coe v5))))))
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v10)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vaddr_58 v6 v7 v8
        -> coe
             du_use_380 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_named_370 (coe v1) (coe v6) (coe v4)
                     (coe
                        du_run_340 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3682
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3668
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v8))
                           (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                        (coe du_withI_350 (coe v9) (coe v5)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_valloc_64 v6 v7
        -> coe
             du_named_370 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_340 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3696
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7))
                (coe v5))
      C_vfree_70 v6 v7
        -> coe
             du_use_380 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe
                        du_run_340 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3702
                           (coe v7))
                        (coe du_withI_350 (coe v8) (coe v5)))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vlit_76 v6 v7 v8
        -> coe
             du_named_370 (coe v1) (coe v7) (coe v4)
             (coe du_run_340 (coe v0) (coe v2 v6 v8) (coe v5))
      C_vtag_82 v6 v7
        -> coe
             du_named_370 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_340 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3682
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3670 (coe v7))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v5))
      C_vcode_86 v6 v7
        -> coe
             du_named_370 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_340 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3682
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_3678 (coe v7))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v5))
      C_vop_94 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v9 ->
                coe
                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                  (coe
                     du_sets_288 (coe v1) (coe v4) (coe v8)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_opRun_484 (coe v0) (coe v6) (coe v9)
                           (coe MAlonzo.Code.Data.List.Base.du_length_268 v8) (coe v5))))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe
                        du_opRun_484 (coe v0) (coe v6) (coe v9)
                        (coe MAlonzo.Code.Data.List.Base.du_length_268 v8) (coe v5))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                (coe
                   C_mem_332
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1074
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1058
                         (coe d_loc_328 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1060
                         (coe d_loc_328 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1062
                         (coe d_loc_328 (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1066
                         (coe d_loc_328 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1068
                         (coe d_loc_328 (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1072
                         (coe d_loc_328 (coe v5))))
                   (coe d_alloc_330 (coe v5))))
             (coe du_gets_308 (coe v4) (coe v7))
      C_vnz_100 v6 v7
        -> coe
             du_use_380 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     du_named_370 (coe v1) (coe v6) (coe v4)
                     (coe du_nzRun_502 (coe v0) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vz_106 v6 v7
        -> coe
             du_use_380 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     du_named_370 (coe v1) (coe v6) (coe v4)
                     (coe du_zRun_512 (coe v0) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vcall_112 v6 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                C_mem_332
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1074
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1058
                      (coe d_loc_328 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1060
                      (coe d_loc_328 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1062
                      (coe d_loc_328 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1066
                      (coe d_loc_328 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1068
                      (coe d_loc_328 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1072
                      (coe d_loc_328 (coe v5))))
                (coe d_alloc_330 (coe v5)))
      C_vcallc_122 v6 v7 v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                C_mem_332
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1074
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1058
                      (coe d_loc_328 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1060
                      (coe d_loc_328 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1062
                      (coe d_loc_328 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1066
                      (coe d_loc_328 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1068
                      (coe d_loc_328 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1072
                      (coe d_loc_328 (coe v5))))
                (coe d_alloc_330 (coe v5)))
      C_vfreec_130 v6 v7 v8
        -> coe
             du_use_380 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_use_380 (coe v4) (coe v7) (coe v5)
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                             (coe
                                du_run_340 (coe v0)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3706
                                   (coe v8))
                                (coe
                                   du_withI_350 (coe v10) (coe du_withO_352 (coe v9) (coe v5))))))
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v10)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vpush_134 v6
        -> coe
             du_use_380 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v7 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe du_pushM_518 (coe v0) (coe v7) (coe v5))))
             (coe
                (\ v7 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v7)))
      C_vpop_138 v6
        -> coe
             du_named_370 (coe v1) (coe v6) (coe v4) (coe du_popM_552 (coe v5))
      C_vpushz_144 v6 v7
        -> coe
             du_use_380 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe du_pushzM_542 (coe v0) (coe v7) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vtake_150 v6 v7
        -> coe
             du_named_370 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_340 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3708
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_858
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7)))
                (coe v5))
      C_vgive_156 v6 v7
        -> coe
             du_use_380 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe
                        du_run_340 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3708
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_860
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7)))
                        (coe du_withO_352 (coe v8) (coe v5)))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vbump_162 v6 v7
        -> coe
             du_named_370 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_340 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3708
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_862
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7)))
                (coe v5))
      C_vbumpt_168 v6 v7
        -> coe
             du_named_370 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_340 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3708
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_864
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7)))
                (coe v5))
      C_vfits_170
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                du_run_340 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3708
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_866))
                (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine._.Env
d_Env_824 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) -> ()
d_Env_824 = erased
-- Once.LinCore.VCode.Syntax.Machine._.Kind
d_Kind_826 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Syntax.Machine._.Mem
d_Mem_828 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Syntax.Machine._.W
d_W_832 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) -> ()
d_W_832 = erased
-- Once.LinCore.VCode.Syntax.Machine._.ansM
d_ansM_834 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  T_Kind_422 -> Integer -> T_Mem_322 -> T_Mem_322
d_ansM_834 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_ansM_834 v1
du_ansM_834 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_422 -> Integer -> T_Mem_322 -> T_Mem_322
du_ansM_834 v0 = coe du_ansM_450 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.ansOut
d_ansOut_836 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  T_Kind_422 ->
  Integer ->
  Integer -> T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ansOut_836 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_ansOut_836 v1
du_ansOut_836 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_422 ->
  Integer ->
  Integer -> T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ansOut_836 v0 = coe du_ansOut_464 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.argM
d_argM_838 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  T_Kind_422 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_322 -> T_Mem_322
d_argM_838 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_argM_838 v1
du_argM_838 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_422 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_322 -> T_Mem_322
du_argM_838 v0 = coe du_argM_434 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.bufIn
d_bufIn_840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_322 -> T_Mem_322
d_bufIn_840 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_bufIn_840 v1
du_bufIn_840 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_322 -> T_Mem_322
du_bufIn_840 v0 = coe du_bufIn_392 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.bufOut
d_bufOut_842 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  Integer ->
  Integer -> T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bufOut_842 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_bufOut_842 v1
du_bufOut_842 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer -> T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bufOut_842 v0 = coe du_bufOut_406 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.faultM
d_faultM_844 :: T_Mem_322 -> T_Mem_322
d_faultM_844 = coe d_faultM_334
-- Once.LinCore.VCode.Syntax.Machine._.gets
d_gets_846 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_gets_846 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_gets_846
du_gets_846 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_846 = coe du_gets_308
-- Once.LinCore.VCode.Syntax.Machine._.kind
d_kind_854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_422
d_kind_854 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_kind_854
du_kind_854 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_422
du_kind_854 v0 v1 = coe du_kind_432 v1
-- Once.LinCore.VCode.Syntax.Machine._.named
d_named_858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_named_858 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_named_858 v3
du_named_858 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_named_858 v0 = coe du_named_370 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.nzRun
d_nzRun_860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
d_nzRun_860 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_nzRun_860 v1
du_nzRun_860 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
du_nzRun_860 v0 = coe du_nzRun_502 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.opRun
d_opRun_862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRun_862 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_opRun_862 v1
du_opRun_862 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opRun_862 v0 = coe du_opRun_484 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.outOf
d_outOf_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  T_Mem_322 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_864 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_outOf_864
du_outOf_864 ::
  T_Mem_322 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_864 = coe du_outOf_366
-- Once.LinCore.VCode.Syntax.Machine._.popM
d_popM_866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) -> T_Mem_322 -> T_Mem_322
d_popM_866 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_popM_866
du_popM_866 :: T_Mem_322 -> T_Mem_322
du_popM_866 = coe du_popM_552
-- Once.LinCore.VCode.Syntax.Machine._.pushIf
d_pushIf_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
d_pushIf_868 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_pushIf_868 v1
du_pushIf_868 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
du_pushIf_868 v0 = coe du_pushIf_526 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.pushM
d_pushM_870 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
d_pushM_870 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_pushM_870 v1
du_pushM_870 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
du_pushM_870 v0 = coe du_pushM_518 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.pushzM
d_pushzM_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
d_pushzM_872 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_pushzM_872 v1
du_pushzM_872 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
du_pushzM_872 v0 = coe du_pushzM_542 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.run
d_run_874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680 ->
  T_Mem_322 -> T_Mem_322
d_run_874 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_run_874 v1
du_run_874 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680 ->
  T_Mem_322 -> T_Mem_322
du_run_874 v0 = coe du_run_340 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.set
d_set_876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_set_876 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_set_876 v3
du_set_876 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_set_876 v0 = coe du_set_278 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.sets
d_sets_878 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_sets_878 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_sets_878 v3
du_sets_878 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_878 v0 = coe du_sets_288 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.stepI
d_stepI_880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_880 ~v0 v1 ~v2 v3 v4 ~v5 = du_stepI_880 v1 v3 v4
du_stepI_880 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_322 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_880 v0 v1 v2 = coe du_stepI_558 (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Syntax.Machine._.use
d_use_882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_322 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_322 -> AgdaAny) -> AgdaAny
d_use_882 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_use_882
du_use_882 ::
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_322 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_322 -> AgdaAny) -> AgdaAny
du_use_882 v0 v1 v2 v3 v4 v5 = coe du_use_380 v1 v2 v3 v4 v5
-- Once.LinCore.VCode.Syntax.Machine._.withI
d_withI_884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
d_withI_884 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_withI_884
du_withI_884 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
du_withI_884 = coe du_withI_350
-- Once.LinCore.VCode.Syntax.Machine._.withO
d_withO_886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
d_withO_886 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_withO_886
du_withO_886 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
du_withO_886 = coe du_withO_352
-- Once.LinCore.VCode.Syntax.Machine._.zRun
d_zRun_888 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
d_zRun_888 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_zRun_888 v1
du_zRun_888 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_322 -> T_Mem_322
du_zRun_888 v0 = coe du_zRun_512 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.Mem.alloc
d_alloc_900 ::
  T_Mem_322 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1420
d_alloc_900 v0 = coe d_alloc_330 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.Mem.loc
d_loc_902 ::
  T_Mem_322 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1038
d_loc_902 v0 = coe d_loc_328 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine.VProg
d_VProg_918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) -> ()
d_VProg_918 = erased
-- Once.LinCore.VCode.Syntax.Machine.findFn
d_findFn_920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  [T_VFun_214] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe T_VFun_214
d_findFn_920 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_findFn_920 v6 v7
du_findFn_920 ::
  [T_VFun_214] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe T_VFun_214
du_findFn_920 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
                (coe
                   MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94
                   (coe d_name_230 (coe v2)) (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             (coe du_findFn_920 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.blockAt
d_blockAt_930 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  [T_VBlock_198] -> Integer -> Maybe T_VBlock_198
d_blockAt_930 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_blockAt_930 v6 v7
du_blockAt_930 :: [T_VBlock_198] -> Integer -> Maybe T_VBlock_198
du_blockAt_930 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_blockAt_930 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp
d_Susp_944 a0 a1 a2 a3 a4 a5 = ()
data T_Susp_944
  = C_susp_966 Integer [T_VBlock_198]
               (AgdaAny ->
                Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
               T_VCode_174 [AgdaAny]
-- Once.LinCore.VCode.Syntax.Machine.Susp.sframe
d_sframe_956 :: T_Susp_944 -> Integer
d_sframe_956 v0
  = case coe v0 of
      C_susp_966 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.sblocks
d_sblocks_958 :: T_Susp_944 -> [T_VBlock_198]
d_sblocks_958 v0
  = case coe v0 of
      C_susp_966 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.senv
d_senv_960 ::
  T_Susp_944 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_senv_960 v0
  = case coe v0 of
      C_susp_966 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.scode
d_scode_962 :: T_Susp_944 -> T_VCode_174
d_scode_962 v0
  = case coe v0 of
      C_susp_966 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.sres
d_sres_964 :: T_Susp_944 -> [AgdaAny]
d_sres_964 v0
  = case coe v0 of
      C_susp_966 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState
d_VState_968 a0 a1 a2 a3 a4 a5 = ()
data T_VState_968
  = C_vstate_994 Integer [T_VBlock_198] T_VCode_174
                 (AgdaAny ->
                  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
                 T_Mem_322 [T_Susp_944]
-- Once.LinCore.VCode.Syntax.Machine.VState.frame
d_frame_982 :: T_VState_968 -> Integer
d_frame_982 v0
  = case coe v0 of
      C_vstate_994 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.blocks
d_blocks_984 :: T_VState_968 -> [T_VBlock_198]
d_blocks_984 v0
  = case coe v0 of
      C_vstate_994 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.code
d_code_986 :: T_VState_968 -> T_VCode_174
d_code_986 v0
  = case coe v0 of
      C_vstate_994 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.env
d_env_988 ::
  T_VState_968 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_988 v0
  = case coe v0 of
      C_vstate_994 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.vmem
d_vmem_990 :: T_VState_968 -> T_Mem_322
d_vmem_990 v0
  = case coe v0 of
      C_vstate_994 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.stack
d_stack_992 :: T_VState_968 -> [T_Susp_944]
d_stack_992 v0
  = case coe v0 of
      C_vstate_994 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.∅
d_'8709'_996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_'8709'_996 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_'8709'_996
du_'8709'_996 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_'8709'_996 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Syntax.Machine.enterM
d_enterM_998 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) -> Integer -> T_Mem_322 -> T_Mem_322
d_enterM_998 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_enterM_998 v1 v6 v7
du_enterM_998 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_Mem_322 -> T_Mem_322
du_enterM_998 v0 v1 v2
  = case coe v2 of
      C_mem_332 v3 v4
        -> coe
             C_mem_332
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1074
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1058 (coe v3))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_clear'45'frame_1696 (coe v0)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1060 (coe v3))
                   (coe
                      MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_136 v0
                      (coe
                         MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_136 v0
                         (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1550
                            (coe v4))
                         (1 :: Integer))
                      v1)
                   (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1062 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1064 (coe v3))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1066 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1068 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1070 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1072 (coe v3)))
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_grow'45'frame_1798 (coe v0)
                (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_enter'45'call_1336 (coe v0)
                   (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.leaveM
d_leaveM_1008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) -> Integer -> T_Mem_322 -> T_Mem_322
d_leaveM_1008 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_leaveM_1008 v6 v7
du_leaveM_1008 :: Integer -> T_Mem_322 -> T_Mem_322
du_leaveM_1008 v0 v1
  = case coe v1 of
      C_mem_332 v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1554
                   (coe v3)))
             (coe
                C_mem_332 (coe v2)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_leave'45'frame_1352
                   (coe v3)))
             (coe
                C_mem_332
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1074
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1058 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1060 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1062 (coe v2))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1066 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1068 (coe v2))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1072 (coe v2)))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.faultS
d_faultS_1016 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) -> T_VState_968 -> T_VState_968
d_faultS_1016 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_faultS_1016 v6
du_faultS_1016 :: T_VState_968 -> T_VState_968
du_faultS_1016 v0
  = coe
      C_vstate_994 (coe d_frame_982 (coe v0)) (coe d_blocks_984 (coe v0))
      (coe d_code_986 (coe v0)) (coe d_env_988 (coe v0))
      (coe
         C_mem_332
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1074
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1058
               (coe d_loc_328 (coe d_vmem_990 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1060
               (coe d_loc_328 (coe d_vmem_990 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1062
               (coe d_loc_328 (coe d_vmem_990 (coe v0))))
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1066
               (coe d_loc_328 (coe d_vmem_990 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1068
               (coe d_loc_328 (coe d_vmem_990 (coe v0))))
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1072
               (coe d_loc_328 (coe d_vmem_990 (coe v0)))))
         (coe d_alloc_330 (coe d_vmem_990 (coe v0))))
      (coe d_stack_992 (coe v0))
-- Once.LinCore.VCode.Syntax.Machine.callS
d_callS_1020 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  T_VState_968 ->
  Maybe T_VFun_214 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VCode_174 -> [AgdaAny] -> T_VState_968
d_callS_1020 ~v0 v1 ~v2 v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_callS_1020 v1 v3 v5 v6 v7 v8 v9 v10
du_callS_1020 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (T_VFun_214 -> Integer) ->
  T_VState_968 ->
  Maybe T_VFun_214 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VCode_174 -> [AgdaAny] -> T_VState_968
du_callS_1020 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             C_vstate_994 (coe v2 v8) (coe d_blocks_238 (coe v8))
             (coe d_entry_236 (coe v8))
             (coe
                du_sets_288 (coe v1) (\ v9 -> coe du_'8709'_996)
                (coe d_params_234 (coe v8)) (coe v5))
             (coe du_enterM_998 (coe v0) (coe v2 v8) (coe d_vmem_990 (coe v3)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   C_susp_966 (coe d_frame_982 (coe v3)) (coe d_blocks_984 (coe v3))
                   (coe d_env_988 (coe v3)) (coe v6) (coe v7))
                (coe d_stack_992 (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_faultS_1016 (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.jumpS
d_jumpS_1040 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  T_VState_968 -> Integer -> [AgdaAny] -> T_VState_968
d_jumpS_1040 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_jumpS_1040 v3 v6 v7 v8
du_jumpS_1040 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  T_VState_968 -> Integer -> [AgdaAny] -> T_VState_968
du_jumpS_1040 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v4 ->
         coe
           MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
           (\ v5 ->
              coe
                C_vstate_994 (coe d_frame_982 (coe v1)) (coe d_blocks_984 (coe v1))
                (coe d_body_208 (coe v4))
                (coe
                   du_sets_288 (coe v0) (coe d_env_988 (coe v1))
                   (coe d_params_206 (coe v4)) (coe v5))
                (coe d_vmem_990 (coe v1)) (coe d_stack_992 (coe v1)))
           (coe du_faultS_1016 (coe v1))
           (coe du_gets_308 (coe d_env_988 (coe v1)) (coe v3)))
      (coe du_faultS_1016 (coe v1))
      (coe du_blockAt_930 (coe d_blocks_984 (coe v1)) (coe v2))
-- Once.LinCore.VCode.Syntax.Machine.retS
d_retS_1052 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  T_VState_968 ->
  [T_Susp_944] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VState_968
d_retS_1052 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_retS_1052 v3 v6 v7 v8
du_retS_1052 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  T_VState_968 ->
  [T_Susp_944] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VState_968
du_retS_1052 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe du_faultS_1016 (coe v1)
      (:) v4 v5
        -> case coe v4 of
             C_susp_966 v6 v7 v8 v9 v10
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
                      -> coe
                           C_vstate_994 (coe v6) (coe v7) (coe v9)
                           (coe du_sets_288 (coe v0) (coe v8) (coe v10) (coe v11))
                           (coe
                              du_leaveM_1008 (coe d_frame_982 (coe v1))
                              (coe d_vmem_990 (coe v1)))
                           (coe v5)
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                      -> coe du_faultS_1016 (coe v1)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.codeEntry
d_codeEntry_1088 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  T_Mem_322 -> Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_codeEntry_1088 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_codeEntry_1088 v6
du_codeEntry_1088 ::
  T_Mem_322 -> Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_codeEntry_1088 v0
  = coe du_codeOf_1096 (coe du_outOf_366 (coe v0))
-- Once.LinCore.VCode.Syntax.Machine._.codeOf
d_codeOf_1096 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  T_Mem_322 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_codeOf_1096 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_codeOf_1096 v7
du_codeOf_1096 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_codeOf_1096 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v2
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v2))
         _ -> coe v1)
-- Once.LinCore.VCode.Syntax.Machine.stepS
d_stepS_1100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  [T_VFun_214] -> T_VState_968 -> T_VState_968
d_stepS_1100 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_stepS_1100 v1 v3 v4 v5 v6 v7
du_stepS_1100 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  [T_VFun_214] -> T_VState_968 -> T_VState_968
du_stepS_1100 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1064
         (coe d_loc_328 (coe d_vmem_990 (coe v5))))
      (coe v5)
      (coe
         du_go_1114 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe d_code_986 (coe v5)))
-- Once.LinCore.VCode.Syntax.Machine._.e
d_e_1110 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  [T_VFun_214] ->
  T_VState_968 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_e_1110 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_e_1110 v7
du_e_1110 ::
  T_VState_968 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_e_1110 v0 = coe d_env_988 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.m
d_m_1112 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  [T_VFun_214] -> T_VState_968 -> T_Mem_322
d_m_1112 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_m_1112 v7
du_m_1112 :: T_VState_968 -> T_Mem_322
du_m_1112 v0 = coe d_vmem_990 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.go
d_go_1114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  [T_VFun_214] -> T_VState_968 -> T_VCode_174 -> T_VState_968
d_go_1114 ~v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_go_1114 v1 v3 v4 v5 v6 v7 v8
du_go_1114 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  [T_VFun_214] -> T_VState_968 -> T_VCode_174 -> T_VState_968
du_go_1114 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      C__'10814'__178 v7 v8
        -> let v9
                 = coe
                     C_vstate_994 (coe d_frame_982 (coe v5)) (coe d_blocks_984 (coe v5))
                     (coe v8)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_stepI_558 (coe v0) (coe v1) (coe v2) (coe v7)
                           (coe du_e_1110 (coe v5)) (coe du_m_1112 (coe v5))))
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                        (coe
                           du_stepI_558 (coe v0) (coe v1) (coe v2) (coe v7)
                           (coe du_e_1110 (coe v5)) (coe du_m_1112 (coe v5))))
                     (coe d_stack_992 (coe v5)) in
           coe
             (case coe v7 of
                C_vcall_112 v10 v11 v12
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                       (\ v13 ->
                          coe
                            du_callS_1020 (coe v0) (coe v1) (coe v3) (coe v5)
                            (coe
                               du_findFn_920 (coe v4)
                               (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v10)))
                            (coe v13) (coe v8) (coe v12))
                       (coe du_faultS_1016 (coe v5))
                       (coe du_gets_308 (coe du_e_1110 (coe v5)) (coe v11))
                C_vcallc_122 v10 v11 v12 v13
                  -> coe
                       du_use_380 (coe du_e_1110 (coe v5)) (coe v10)
                       (coe du_m_1112 (coe v5))
                       (coe
                          (\ v14 ->
                             coe
                               MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                               (\ v15 ->
                                  coe
                                    MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                                    (\ v16 ->
                                       coe
                                         du_callS_1020 (coe v0) (coe v1) (coe v3)
                                         (coe
                                            C_vstate_994 (coe d_frame_982 (coe v5))
                                            (coe d_blocks_984 (coe v5)) (coe d_code_986 (coe v5))
                                            (coe d_env_988 (coe v5))
                                            (coe
                                               du_run_340 (coe v0)
                                               (coe
                                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3682
                                                  (coe
                                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3664
                                                     (coe
                                                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3656
                                                        (coe
                                                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                                        (coe v11)))
                                                  (coe
                                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                                               (coe
                                                  du_withI_350 (coe v14) (coe du_m_1112 (coe v5))))
                                            (coe d_stack_992 (coe v5)))
                                         (coe du_findFn_920 (coe v4) (coe v16)) (coe v15) (coe v8)
                                         (coe v13))
                                    (coe du_faultS_1016 (coe v5))
                                    (coe
                                       du_codeEntry_1088
                                       (coe
                                          du_run_340 (coe v0)
                                          (coe
                                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3682
                                             (coe
                                                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3664
                                                (coe
                                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3656
                                                   (coe
                                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                                   (coe v11)))
                                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                                          (coe du_withI_350 (coe v14) (coe du_m_1112 (coe v5))))))
                               (coe du_faultS_1016 (coe v5))
                               (coe du_gets_308 (coe du_e_1110 (coe v5)) (coe v12))))
                       (coe
                          (\ v14 ->
                             coe
                               C_vstate_994 (coe d_frame_982 (coe v5)) (coe d_blocks_984 (coe v5))
                               (coe d_code_986 (coe v5)) (coe d_env_988 (coe v5)) (coe v14)
                               (coe d_stack_992 (coe v5))))
                _ -> coe v9)
      C_jmp_182 v7 v8
        -> coe du_jumpS_1040 (coe v1) (coe v5) (coe v7) (coe v8)
      C_brt_190 v7 v8 v9 v10 v11
        -> coe
             du_use_380 (coe du_e_1110 (coe v5)) (coe v7)
             (coe du_m_1112 (coe v5))
             (coe
                (\ v12 ->
                   coe
                     MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                     (\ v13 ->
                        coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v13)
                          (coe du_jumpS_1040 (coe v1) (coe v5) (coe v8) (coe v9))
                          (coe du_jumpS_1040 (coe v1) (coe v5) (coe v10) (coe v11)))
                     (coe du_faultS_1016 (coe v5))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
                        (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v12)))))
             (coe
                (\ v12 ->
                   coe
                     C_vstate_994 (coe d_frame_982 (coe v5)) (coe d_blocks_984 (coe v5))
                     (coe d_code_986 (coe v5)) (coe d_env_988 (coe v5)) (coe v12)
                     (coe d_stack_992 (coe v5))))
      C_ret_192 v7
        -> coe
             du_retS_1052 (coe v1) (coe v5) (coe d_stack_992 (coe v5))
             (coe du_gets_308 (coe du_e_1110 (coe v5)) (coe v7))
      C_leave_194
        -> coe
             C_vstate_994 (coe d_frame_982 (coe v5)) (coe d_blocks_984 (coe v5))
             (coe d_code_986 (coe v5)) (coe d_env_988 (coe v5))
             (coe
                C_mem_332
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1074
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1058
                      (coe d_loc_328 (coe du_m_1112 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1060
                      (coe d_loc_328 (coe du_m_1112 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1062
                      (coe d_loc_328 (coe du_m_1112 (coe v5))))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1066
                      (coe d_loc_328 (coe du_m_1112 (coe v5))))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1070
                      (coe d_loc_328 (coe du_m_1112 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1072
                      (coe d_loc_328 (coe du_m_1112 (coe v5)))))
                (coe d_alloc_330 (coe du_m_1112 (coe v5))))
             (coe d_stack_992 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.stepsS
d_stepsS_1174 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  [T_VFun_214] -> Integer -> T_VState_968 -> T_VState_968
d_stepsS_1174 ~v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_stepsS_1174 v1 v3 v4 v5 v6 v7 v8
du_stepsS_1174 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680) ->
  (T_VFun_214 -> Integer) ->
  [T_VFun_214] -> Integer -> T_VState_968 -> T_VState_968
du_stepsS_1174 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      0 -> coe v6
      _ -> let v7 = subInt (coe v5) (coe (1 :: Integer)) in
           coe
             (coe
                du_stepsS_1174 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v7)
                (coe
                   du_stepS_1100 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe v6)))
