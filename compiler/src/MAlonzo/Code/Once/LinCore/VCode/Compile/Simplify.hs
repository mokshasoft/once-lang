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

module MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify where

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
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Sink
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.Simplify._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Simplify._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Simplify._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Simplify._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Simplify._.VBlock.body
d_body_242 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_242 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VBlock.params
d_params_244 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_244 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.blocks
d_blocks_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.entry
d_entry_262 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_262 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.frame
d_frame_264 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_264 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.name
d_name_266 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_266 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.params
d_params_268 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_268 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.retw
d_retw_270 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_270 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify.usesK
d_usesK_348 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_usesK_348 ~v0 v1 = du_usesK_348 v1
du_usesK_348 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_usesK_348 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_350 (coe v1))
             (coe du_usesK_348 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.countN
d_countN_370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Integer
d_countN_370 ~v0 v1 v2 = du_countN_370 v1 v2
du_countN_370 :: Integer -> [Integer] -> Integer
du_countN_370 v0 v1
  = case coe v1 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             addInt (coe du_countN_370 (coe v0) (coe v3))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v0) (coe v2)) (coe (1 :: Integer))
                (coe (0 :: Integer)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.renI
d_renI_380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_renI_380 ~v0 v1 v2 = du_renI_380 v1 v2
du_renI_380 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_renI_380 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v0 v2)
             (coe v0 v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0 v2)
             (coe v0 v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v0 v2)
             (coe v3) (coe v0 v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 (coe v0 v2)
             (coe v0 v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 (coe v2)
             (coe v0 v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 (coe v2)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v3))
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 (coe v0 v2)
             (coe v0 v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 (coe v0 v2)
             (coe v0 v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v2)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v3))
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 (coe v0 v2)
             (coe v3)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v4))
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 (coe v0 v2)
             (coe v0 v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v2
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 (coe v0 v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 v2
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 (coe v0 v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfits_170 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vroom_174 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vkeep_178 v2
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vkeep_178 (coe v0 v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 (coe v2)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v3))
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.renK
d_renK_544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_renK_544 ~v0 v1 v2 = du_renK_544 v1 v2
du_renK_544 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_renK_544 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
             (coe du_renI_380 (coe v0) (coe v2))
             (coe du_renK_544 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v2)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v0 v2)
             (coe v3)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v4))
             (coe v5)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v6))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.zipσ
d_zipσ_576 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Integer -> Integer
d_zipσ_576 ~v0 v1 v2 v3 = du_zipσ_576 v1 v2 v3
du_zipσ_576 :: [Integer] -> [Integer] -> Integer -> Integer
du_zipσ_576 v0 v1 v2
  = case coe v0 of
      [] -> coe v2
      (:) v3 v4
        -> case coe v1 of
             [] -> coe v2
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v3) (coe v2)) (coe v5)
                    (coe du_zipσ_576 (coe v4) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.pickL
d_pickL_600 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
d_pickL_600 ~v0 ~v1 v2 v3 v4 = du_pickL_600 v2 v3 v4
du_pickL_600 :: Integer -> AgdaAny -> AgdaAny -> AgdaAny
du_pickL_600 v0 v1 v2
  = case coe v0 of
      0 -> coe v1
      _ -> coe v2
-- Once.LinCore.VCode.Compile.Simplify.litK
d_litK_610 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_litK_610 ~v0 v1 v2 = du_litK_610 v1 v2
du_litK_610 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_litK_610 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             du_litI_612 (coe v0) (coe v2) (coe du_litK_610 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.litI
d_litI_612 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_litI_612 ~v0 v1 v2 v3 = du_litI_612 v1 v2 v3
du_litI_612 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_litI_612 v0 v1 v2
  = let v3
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
              (coe v2) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v4 v5
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v6 v7 v8 v9 v10
                  -> coe
                       du_litIf_614
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe eqInt (coe v4) (coe v6))
                          (coe
                             eqInt (coe du_countN_370 (coe v4) (coe v0)) (coe (1 :: Integer))))
                       (coe v1) (coe v2)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
                          (coe du_pickL_600 (coe v5) (coe v7) (coe v9))
                          (coe du_pickL_600 (coe v5) (coe v8) (coe v10)))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.VCode.Compile.Simplify.litIf
d_litIf_614 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_litIf_614 ~v0 v1 v2 v3 v4 = du_litIf_614 v1 v2 v3 v4
du_litIf_614 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_litIf_614 v0 v1 v2 v3
  = if coe v0
      then coe v3
      else coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
             (coe v2)
-- Once.LinCore.VCode.Compile.Simplify.refsK
d_refsK_680 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_refsK_680 ~v0 v1 = du_refsK_680 v1
du_refsK_680 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_refsK_680 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe du_refsK_680 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.bodyAt
d_bodyAt_702 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_bodyAt_702 ~v0 v1 v2 = du_bodyAt_702 v1 v2
du_bodyAt_702 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_bodyAt_702 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_bodyAt_702 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.refsAt
d_refsAt_716 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
d_refsAt_716 ~v0 v1 v2 = du_refsAt_716 v1 v2
du_refsAt_716 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
du_refsAt_716 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         coe
           du_refsK_680
           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe du_bodyAt_702 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Simplify.addNew
d_addNew_724 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_addNew_724 ~v0 v1 v2 = du_addNew_724 v1 v2
du_addNew_724 :: [Integer] -> [Integer] -> [Integer]
du_addNew_724 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v2 v1)
             (coe du_addNew_724 (coe v3) (coe v1))
             (coe
                du_addNew_724 (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v1)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.reachN
d_reachN_734 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer]
d_reachN_734 ~v0 v1 v2 v3 = du_reachN_734 v1 v2 v3
du_reachN_734 ::
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer]
du_reachN_734 v0 v1 v2
  = case coe v0 of
      0 -> coe v2
      _ -> let v3 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (coe
                du_reachN_734 (coe v3) (coe v1)
                (coe
                   du_addNew_724
                   (coe
                      MAlonzo.Code.Data.List.Base.du_concatMap_246
                      (coe du_refsAt_716 (coe v1)) (coe v2))
                   (coe v2)))
-- Once.LinCore.VCode.Compile.Simplify.reach
d_reach_746 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
d_reach_746 ~v0 v1 v2 = du_reach_746 v1 v2
du_reach_746 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
du_reach_746 v0 v1
  = coe
      du_reachN_734
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v1))
      (coe v1)
      (coe
         du_addNew_724 (coe du_refsK_680 (coe v0))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Simplify.refsAll
d_refsAll_752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer]
d_refsAll_752 ~v0 v1 v2 v3 = du_refsAll_752 v1 v2 v3
du_refsAll_752 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer]
du_refsAll_752 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe du_refsK_680 (coe v0))
      (coe
         MAlonzo.Code.Data.List.Base.du_concatMap_246
         (coe du_refsAt_716 (coe v1)) (coe v2))
-- Once.LinCore.VCode.Compile.Simplify.pureT
d_pureT_760 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_pureT_760 ~v0 v1 = du_pureT_760 v1
du_pureT_760 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_pureT_760 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
           -> coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Sink.du_pureE_350
                (coe
                   MAlonzo.Code.Once.SigOp.Info.du_effect_216
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v2)))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.testK
d_testK_786 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_testK_786 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> coe d_testK'8242'_788 (coe v0) (coe v1) (coe v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v3 v4
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v3
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.testK′
d_testK'8242'_788 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_testK'8242'_788 v0 v1 v2 v3
  = case coe v1 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_pureT_760 (coe v2))
                (coe d_testK_786 (coe v0) (coe v4) (coe v3)))
-- Once.LinCore.VCode.Compile.Simplify.defsK
d_defsK_830 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_defsK_830 ~v0 v1 = du_defsK_830 v1
du_defsK_830 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_defsK_830 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_352 (coe v1))
             (coe du_defsK_830 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.freshσ
d_freshσ_852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer -> [Integer] -> [Integer] -> Integer -> Integer
d_freshσ_852 ~v0 v1 v2 v3 v4 v5 = du_freshσ_852 v1 v2 v3 v4 v5
du_freshσ_852 ::
  [Integer] ->
  Integer -> [Integer] -> [Integer] -> Integer -> Integer
du_freshσ_852 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v4 v0)
      (coe addInt (coe v1) (coe v4))
      (coe du_zipσ_576 (coe v2) (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Simplify.ownK
d_ownK_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_ownK_864 ~v0 v1 v2 = du_ownK_864 v1 v2
du_ownK_864 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_ownK_864 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v2 ->
            eqInt
              (coe du_countN_370 (coe v2) (coe v0))
              (coe du_countN_370 (coe v2) (coe du_usesK_348 (coe v1)))))
      (coe du_defsK_830 (coe v1))
-- Once.LinCore.VCode.Compile.Simplify.movesP
d_movesP_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_movesP_872 ~v0 v1 v2 v3 = du_movesP_872 v1 v2 v3
du_movesP_872 ::
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_movesP_872 v0 v1 v2
  = case coe v0 of
      [] -> coe v2
      (:) v3 v4
        -> case coe v1 of
             [] -> coe v2
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v3) (coe v5))
                    (coe du_movesP_872 (coe v4) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.disjN
d_disjN_894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_disjN_894 ~v0 v1 v2 = du_disjN_894 v1 v2
du_disjN_894 :: [Integer] -> [Integer] -> Bool
du_disjN_894 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v2 ->
            MAlonzo.Code.Data.Bool.Base.d_not_22
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v2 v0)))
      (coe v1)
-- Once.LinCore.VCode.Compile.Simplify.inlJ
d_inlJ_902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_inlJ_902 v0 v1 v2 ~v3 v4 v5 v6 v7 v8
  = du_inlJ_902 v0 v1 v2 v4 v5 v6 v7 v8
du_inlJ_902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_inlJ_902 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   du_disjN_894
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v8))
                   (coe v6))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      d_testK_786 (coe v0) (coe (4 :: Integer))
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8)))
                   (coe
                      du_ownK_864 (coe v2)
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8)))))
             (coe
                du_movesP_872
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v8))
                (coe v6)
                (coe
                   du_renK_544
                   (coe
                      du_freshσ_852
                      (coe
                         du_defsK_830
                         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8)))
                      (coe mulInt (coe v1) (coe addInt (coe (2 :: Integer)) (coe v4)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8))))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      du_disjN_894
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v8))
                      (coe v6))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe
                         eqInt (coe du_countN_370 (coe v5) (coe v3)) (coe (1 :: Integer)))
                      (coe
                         MAlonzo.Code.Data.Bool.Base.d_not_22
                         (coe eqInt (coe v5) (coe v4)))))
                (coe
                   du_movesP_872
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v8))
                   (coe v6)
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8)))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v5)
                   (coe v6)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v5) (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.inlK
d_inlK_934 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_inlK_934 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v7 v8
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v7)
             (coe
                d_inlK_934 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v8))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v7 v8
        -> coe
             du_inlJ_902 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v7)
             (coe v8) (coe du_bodyAt_702 (coe v3) (coe v7))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v7 v8 v9 v10 v11
        -> coe v6
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v7 -> coe v6
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.inlBs
d_inlBs_1006 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_inlBs_1006 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      [] -> coe v7
      (:) v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v6 v5)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v8))
                   (coe
                      d_inlK_934 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8))))
                (coe v8))
             (coe
                d_inlBs_1006 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe addInt (coe (1 :: Integer)) (coe v6)) (coe v9))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.roundU
d_roundU_1036 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_roundU_1036 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         d_inlK_934 (coe v0) (coe v1) (coe v6) (coe v3) (coe v5)
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v3) (coe v2))
      (coe
         d_inlBs_1006 (coe v0) (coe v1) (coe v6) (coe v3) (coe v5) (coe v4)
         (coe (0 :: Integer)) (coe v3))
-- Once.LinCore.VCode.Compile.Simplify.roundRs
d_roundRs_1050 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_roundRs_1050 v0 v1 v2 v3 v4 v5
  = coe
      d_roundU_1036 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe du_usesK_348 (coe v2))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v6 ->
                  coe
                    du_usesK_348
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v6))))
            (coe v3)))
-- Once.LinCore.VCode.Compile.Simplify.roundR
d_roundR_1064 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_roundR_1064 v0 v1 v2 v3 v4
  = coe
      d_roundRs_1050 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe du_refsAll_752 (coe v2) (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Simplify.Facts
d_Facts_1074 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Facts_1074 = erased
-- Once.LinCore.VCode.Compile.Simplify.lookF
d_lookF_1076 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Maybe Bool
d_lookF_1076 ~v0 v1 v2 = du_lookF_1076 v1 v2
du_lookF_1076 ::
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Maybe Bool
du_lookF_1076 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v0) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                    (coe du_lookF_1076 (coe v0) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.killF
d_killF_1088 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_killF_1088 ~v0 v1 v2 = du_killF_1088 v1 v2
du_killF_1088 ::
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_killF_1088 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v0) (coe v4)) (coe du_killF_1088 (coe v0) (coe v3))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                       (coe du_killF_1088 (coe v0) (coe v3)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.killsF
d_killsF_1100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_killsF_1100 ~v0 v1 v2 = du_killsF_1100 v1 v2
du_killsF_1100 ::
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_killsF_1100 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             du_killsF_1100 (coe v3) (coe du_killF_1088 (coe v2) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.setF
d_setF_1110 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Maybe Bool ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_setF_1110 ~v0 v1 v2 v3 = du_setF_1110 v1 v2 v3
du_setF_1110 ::
  Integer ->
  Maybe Bool ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_setF_1110 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v3))
             (coe du_killF_1088 (coe v0) (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_killF_1088 (coe v0) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.stepF
d_stepF_1122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_stepF_1122 ~v0 v1 v2 = du_stepF_1122 v1 v2
du_stepF_1122 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_stepF_1122 v0 v1
  = let v2
          = coe
              du_killsF_1100
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_352 (coe v0))
              (coe v1) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v3 v4
           -> coe
                du_setF_1110 (coe v3) (coe du_lookF_1076 (coe v4) (coe v1))
                (coe v1)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v3 v4
           -> coe
                du_setF_1110 (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                   (coe eqInt (coe v4) (coe (0 :: Integer))))
                (coe v1)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Simplify.bindF
d_bindF_1140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_bindF_1140 ~v0 v1 v2 v3 v4 = du_bindF_1140 v1 v2 v3 v4
du_bindF_1140 ::
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_bindF_1140 v0 v1 v2 v3
  = case coe v0 of
      [] -> coe v3
      (:) v4 v5
        -> case coe v1 of
             [] -> coe v3
             (:) v6 v7
               -> coe
                    du_bindF_1140 (coe v5) (coe v7) (coe v2)
                    (coe
                       du_setF_1110 (coe v4) (coe du_lookF_1076 (coe v6) (coe v2))
                       (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.bindAll
d_bindAll_1168 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_bindAll_1168 ~v0 v1 v2 v3 = du_bindAll_1168 v1 v2 v3
du_bindAll_1168 ::
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_bindAll_1168 v0 v1 v2
  = coe
      du_bindF_1140 (coe v0) (coe v1) (coe v2)
      (coe du_killsF_1100 (coe v0) (coe v2))
-- Once.LinCore.VCode.Compile.Simplify.edgeF
d_edgeF_1176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_edgeF_1176 ~v0 v1 v2 v3 v4 = du_edgeF_1176 v1 v2 v3 v4
du_edgeF_1176 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_edgeF_1176 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v4 v5
        -> coe
             du_edgeF_1176 (coe v0) (coe v1) (coe v5)
             (coe du_stepF_1122 (coe v4) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v4))
             (coe du_bindAll_1168 (coe v1) (coe v5) (coe v3))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v4 v5 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v5))
             (coe
                du_bindAll_1168 (coe v1) (coe v6)
                (coe
                   du_setF_1110 (coe v4)
                   (coe
                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                   (coe v3)))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v0) (coe v7))
                (coe
                   du_bindAll_1168 (coe v1) (coe v8)
                   (coe
                      du_setF_1110 (coe v4)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                      (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v4
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.predIx
d_predIx_1228 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Maybe Integer
d_predIx_1228 ~v0 v1 v2 v3 = du_predIx_1228 v1 v2 v3
du_predIx_1228 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Maybe Integer
du_predIx_1228 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v0
                (coe
                   du_refsK_680
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3))))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1))
             (coe
                du_predIx_1228 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.factsIn
d_factsIn_1242 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_factsIn_1242 v0 v1 v2 v3 v4 v5
  = case coe v1 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> let v6 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   eqInt (coe du_countN_370 (coe v5) (coe v4)) (coe (1 :: Integer)))
                (coe
                   d_factsAt_1244 (coe v0) (coe v6) (coe v2) (coe v3) (coe v4)
                   (coe v5)
                   (coe
                      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                      (\ v7 ->
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v7))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                      (coe du_bodyAt_702 (coe v3) (coe v5))))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Simplify.factsAt
d_factsAt_1244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_factsAt_1244 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v5
         (coe du_refsK_680 (coe v2)))
      (coe
         du_edgeF_1176 (coe v5) (coe v6) (coe v2)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         d_factsPre_1246 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v5) (coe v6)
         (coe du_predIx_1228 (coe v5) (coe (0 :: Integer)) (coe v3)))
-- Once.LinCore.VCode.Compile.Simplify.factsPre
d_factsPre_1246 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_factsPre_1246 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v9 ->
                coe
                  du_edgeF_1176 (coe v5) (coe v6)
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v9))
                  (coe
                     d_factsIn_1242 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                     (coe v8)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe du_bodyAt_702 (coe v3) (coe v8))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.thrK
d_thrK_1306 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_thrK_1306 ~v0 v1 v2 = du_thrK_1306 v1 v2
du_thrK_1306 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_thrK_1306 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
             (coe du_thrK_1306 (coe du_stepF_1122 (coe v2) (coe v0)) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe
             du_thrB_1308 (coe du_lookF_1076 (coe v2) (coe v0)) (coe v2)
             (coe v3) (coe v4) (coe v5) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.thrB
d_thrB_1308 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Bool ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_thrB_1308 ~v0 v1 v2 v3 v4 v5 v6 = du_thrB_1308 v1 v2 v3 v4 v5 v6
du_thrB_1308 ::
  Maybe Bool ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_thrB_1308 v0 v1 v2 v3 v4 v5
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> if coe v6
             then coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v2) (coe v3)
             else coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v4) (coe v5)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v1) (coe v2)
             (coe v3) (coe v4) (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.thrBs
d_thrBs_1370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_thrBs_1370 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      [] -> coe v6
      (:) v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v5 v4)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v7))
                   (coe
                      du_thrK_1306
                      (coe
                         d_factsIn_1242 (coe v0) (coe (4 :: Integer)) (coe v1) (coe v2)
                         (coe v3) (coe v5))
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v7))))
                (coe v7))
             (coe
                d_thrBs_1370 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe addInt (coe (1 :: Integer)) (coe v5)) (coe v8))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.thrR
d_thrR_1396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_thrR_1396 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         du_thrK_1306 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe v1))
      (coe
         d_thrBs_1370 (coe v0) (coe v1) (coe v2)
         (coe du_refsAll_752 (coe v1) (coe v2) (coe v3)) (coe v3)
         (coe (0 :: Integer)) (coe v2))
-- Once.LinCore.VCode.Compile.Simplify.thrEB
d_thrEB_1404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_thrEB_1404 v0 v1
  = coe
      d_thrR_1396 (coe v0)
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))
      (coe
         du_reach_746
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1))
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))
-- Once.LinCore.VCode.Compile.Simplify.rounds
d_rounds_1408 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_rounds_1408 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                d_rounds_1408 (coe v0) (coe v1) (coe v4)
                (coe
                   d_thrEB_1404 (coe v0)
                   (coe
                      d_roundR_1064 (coe v0) (coe v1)
                      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
                      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))
                      (coe
                         du_reach_746
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))))))
-- Once.LinCore.VCode.Compile.Simplify.specT
d_specT_1420 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_specT_1420 ~v0 v1 = du_specT_1420 v1
du_specT_1420 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_specT_1420 v0
  = let v1 = coe du_pureT_760 (coe v0) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.specOK
d_specOK_1434 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_specOK_1434 ~v0 v1 v2 = du_specOK_1434 v1 v2
du_specOK_1434 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_specOK_1434 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
           -> case coe v0 of
                0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> let v5 = subInt (coe v0) (coe (1 :: Integer)) in
                     coe
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe du_specT_1420 (coe v3))
                          (coe du_specOK_1434 (coe v5) (coe v4)))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Simplify.resolveT
d_resolveT_1462 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Bool ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_resolveT_1462 ~v0 v1 v2 v3 v4 v5
  = du_resolveT_1462 v1 v2 v3 v4 v5
du_resolveT_1462 ::
  Maybe Bool ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_resolveT_1462 v0 v1 v2 v3 v4
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> if coe v5
             then coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v1) (coe v2))
             else coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v3) (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.resolveB
d_resolveB_1488 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_resolveB_1488 ~v0 v1 v2 = du_resolveB_1488 v1 v2
du_resolveB_1488 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_resolveB_1488 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v0)
                (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.resolveK
d_resolveK_1496 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_resolveK_1496 ~v0 v1 v2 = du_resolveK_1496 v1 v2
du_resolveK_1496 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_resolveK_1496 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
           -> coe
                du_resolveB_1488 (coe v3)
                (coe
                   du_resolveK_1496 (coe du_stepF_1122 (coe v3) (coe v0)) (coe v4))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
           -> coe
                du_resolveT_1462 (coe du_lookF_1076 (coe v3) (coe v0)) (coe v4)
                (coe v5) (coe v6) (coe v7)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Simplify.specIf
d_specIf_1520 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_specIf_1520 ~v0 v1 v2 v3 = du_specIf_1520 v1 v2 v3
du_specIf_1520 ::
  Bool ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_specIf_1520 v0 v1 v2
  = if coe v0
      then case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 (coe v1)
                       (coe v3))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Compile.Simplify.specBlk
d_specBlk_1532 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_specBlk_1532 ~v0 v1 v2 v3 = du_specBlk_1532 v1 v2 v3
du_specBlk_1532 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_specBlk_1532 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             du_specIf_1520
             (coe
                du_specOK_1434 (coe (6 :: Integer))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3))
             (coe
                du_resolveK_1496
                (coe
                   du_bindAll_1168
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3))
                   (coe v1) (coe v0))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.SpecS
d_SpecS_1544 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_SpecS_1544 = erased
-- Once.LinCore.VCode.Compile.Simplify.specE
d_specE_1546 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specE_1546 ~v0 v1 v2 v3 = du_specE_1546 v1 v2 v3
du_specE_1546 ::
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specE_1546 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v4)
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                       (coe addInt (coe (1 :: Integer)) (coe v5)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specI
d_specI_1560 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specI_1560 ~v0 v1 v2 = du_specI_1560 v1 v2
du_specI_1560 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specI_1560 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v0)
                (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specK
d_specK_1568 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specK_1568 ~v0 v1 v2 v3 v4 = du_specK_1568 v1 v2 v3 v4
du_specK_1568 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specK_1568 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v4 v5
        -> coe
             du_specI_1560 (coe v4)
             (coe
                du_specK_1568 (coe v0) (coe du_stepF_1122 (coe v4) (coe v1))
                (coe v5) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v4 v5
        -> coe
             du_specJ_1574
             (coe
                du_specE_1546
                (coe
                   du_specBlk_1532 (coe v1) (coe v5)
                   (coe du_bodyAt_702 (coe v0) (coe v4)))
                (coe v4) (coe v3))
             (coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v4 v5 v6 v7 v8
        -> coe
             du_specBr_1570 (coe v0) (coe v4)
             (coe
                du_specE_1546
                (coe
                   du_specBlk_1532
                   (coe
                      du_setF_1110 (coe v4)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                      (coe v1))
                   (coe v6) (coe du_bodyAt_702 (coe v0) (coe v5)))
                (coe v5) (coe v3))
             (coe v6)
             (coe
                du_setF_1110 (coe v4)
                (coe
                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                (coe v1))
             (coe v7) (coe v8)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specBr
d_specBr_1570 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specBr_1570 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_specBr_1570 v1 v2 v3 v4 v5 v6 v7
du_specBr_1570 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specBr_1570 v0 v1 v2 v3 v4 v5 v6
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
        -> coe
             du_specBr2_1572 (coe v1) (coe v7) (coe v3)
             (coe
                du_specE_1546
                (coe
                   du_specBlk_1532 (coe v4) (coe v6)
                   (coe du_bodyAt_702 (coe v0) (coe v5)))
                (coe v5) (coe v8))
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specBr2
d_specBr2_1572 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specBr2_1572 ~v0 v1 v2 v3 v4 v5 = du_specBr2_1572 v1 v2 v3 v4 v5
du_specBr2_1572 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specBr2_1572 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v0) (coe v1)
                (coe v2) (coe v5) (coe v4))
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specJ
d_specJ_1574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specJ_1574 ~v0 v1 v2 = du_specJ_1574 v1 v2
du_specJ_1574 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specJ_1574 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v2) (coe v1))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.consB
d_consB_1660 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consB_1660 ~v0 v1 v2 = du_consB_1660 v1 v2
du_consB_1660 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consB_1660 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specBs
d_specBs_1668 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specBs_1668 v0 v1 v2 v3
  = case coe v2 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      (:) v4 v5
        -> coe
             d_specB1_1670 (coe v0) (coe v1) (coe v5)
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v4))
             (coe
                du_specK_1568 (coe v1)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specB1
d_specB1_1670 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specB1_1670 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> coe
             du_consB_1660
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 (coe v3)
                (coe v5))
             (coe d_specBs_1668 (coe v0) (coe v1) (coe v2) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specEB2
d_specEB2_1694 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specEB2_1694 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             du_specEB3_1696 (coe v3)
             (coe d_specBs_1668 (coe v0) (coe v2) (coe v2) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specEB3
d_specEB3_1696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specEB3_1696 ~v0 v1 v2 = du_specEB3_1696 v1 v2
du_specEB3_1696 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specEB3_1696 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0)
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v2) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specEB
d_specEB_1712 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specEB_1712 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             d_specEB2_1694 (coe v0)
             (coe
                du_specK_1568 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v2)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe MAlonzo.Code.Data.List.Base.du_length_268 v3)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.mentionsI
d_mentionsI_1718 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_mentionsI_1718 ~v0 v1 v2 = du_mentionsI_1718 v1 v2
du_mentionsI_1718 ::
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_mentionsI_1718 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v0
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_350
            (coe v1)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v0
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_352
            (coe v1)))
-- Once.LinCore.VCode.Compile.Simplify.firstMv
d_firstMv_1724 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Maybe Integer
d_firstMv_1724 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v4 v5
           -> coe d_firstMvI_1726 (coe v0) (coe v1) (coe v4) (coe v5)
         _ -> coe v3)
-- Once.LinCore.VCode.Compile.Simplify.firstMvI
d_firstMvI_1726 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Maybe Integer
d_firstMvI_1726 v0 v1 v2 v3
  = let v4
          = coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v1
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_350
                    (coe v2)))
              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
              (coe d_firstMv_1724 (coe v0) (coe v1) (coe v3)) in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v5 v6
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v6) (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v1
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_350
                         (coe v2)))
                   (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                   (coe d_firstMv_1724 (coe v0) (coe v1) (coe v3)))
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.Simplify.cleanTo
d_cleanTo_1752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_cleanTo_1752 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v5 v6
           -> coe d_cleanToI_1754 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6)
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.Simplify.cleanToI
d_cleanToI_1754 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_cleanToI_1754 v0 v1 v2 v3 v4
  = let v5
          = MAlonzo.Code.Data.Bool.Base.d__'8743'__24
              (coe
                 MAlonzo.Code.Data.Bool.Base.d_not_22
                 (coe du_mentionsI_1718 (coe v1) (coe v3)))
              (coe d_cleanTo_1752 (coe v0) (coe v1) (coe v2) (coe v4)) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v6 v7
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v7) (coe v2))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d_not_22
                      (coe du_mentionsI_1718 (coe v1) (coe v3)))
                   (coe d_cleanTo_1752 (coe v0) (coe v1) (coe v2) (coe v4)))
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.Simplify.rmMv
d_rmMv_1788 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_rmMv_1788 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> coe d_rmMvI_1790 (coe v0) (coe v1) (coe v3) (coe v4)
      _ -> coe v2
-- Once.LinCore.VCode.Compile.Simplify.rmMvI
d_rmMvI_1790 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_rmMvI_1790 v0 v1 v2 v3
  = let v4
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
              (coe d_rmMv_1788 (coe v0) (coe v1) (coe v3)) in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v5 v6
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v6) (coe v1)) (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
                   (coe d_rmMv_1788 (coe v0) (coe v1) (coe v3)))
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.Simplify.oneDef
d_oneDef_1816 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Maybe Integer
d_oneDef_1816 ~v0 v1 = du_oneDef_1816 v1
du_oneDef_1816 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Maybe Integer
du_oneDef_1816 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
           -> case coe v4 of
                (:) v5 v6
                  -> case coe v6 of
                       [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5)
                       _ -> coe v1
                _ -> coe v1
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.coalK
d_coalK_1840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_coalK_1840 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> coe
             d_coalI_1842 (coe v0) (coe v1) (coe v3)
             (coe d_coalK_1840 (coe v0) (coe v1) (coe v4))
      _ -> coe v2
-- Once.LinCore.VCode.Compile.Simplify.coalI
d_coalI_1842 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_coalI_1842 v0 v1 v2 v3
  = coe
      d_coalD_1844 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe du_oneDef_1816 (coe v2))
-- Once.LinCore.VCode.Compile.Simplify.coalD
d_coalD_1844 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_coalD_1844 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt (coe du_countN_370 (coe v5) (coe v1)) (coe (1 :: Integer)))
             (coe
                d_coalX_1846 (coe v0) (coe v5) (coe v2) (coe v3)
                (coe d_firstMv_1724 (coe v0) (coe v5) (coe v3)))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
                (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.coalX
d_coalX_1846 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_coalX_1846 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_cleanTo_1752 (coe v0) (coe v5) (coe v1) (coe v3))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                (coe
                   du_renI_380
                   (coe
                      (\ v6 ->
                         coe
                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                           (coe eqInt (coe v6) (coe v1)) (coe v5) (coe v6)))
                   (coe v2))
                (coe d_rmMv_1788 (coe v0) (coe v1) (coe v3)))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
                (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.coalU
d_coalU_1894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_coalU_1894 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v1))
      (coe
         d_coalK_1840 (coe v0) (coe v2)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v3 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3))
                 (coe
                    d_coalK_1840 (coe v0) (coe v2)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v1))
-- Once.LinCore.VCode.Compile.Simplify.coalF
d_coalF_1902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_coalF_1902 v0 v1
  = coe
      d_coalU_1894 (coe v0) (coe v1)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_usesK_348
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1)))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v2 ->
                  coe
                    du_usesK_348
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1))))
-- Once.LinCore.VCode.Compile.Simplify.below
d_below_1908 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Integer
d_below_1908 ~v0 v1 v2 = du_below_1908 v1 v2
du_below_1908 :: [Integer] -> Integer -> Integer
du_below_1908 v0 v1
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             addInt (coe du_below_1908 (coe v3) (coe v1))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe ltInt (coe v2) (coe v1)) (coe (1 :: Integer))
                (coe (0 :: Integer)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.relK
d_relK_1918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_relK_1918 ~v0 v1 v2 = du_relK_1918 v1 v2
du_relK_1918 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_relK_1918 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
             (coe du_relK_1918 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v2)
             (coe v0 v3) (coe v4) (coe v0 v5) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.keepBs
d_keepBs_1950 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_keepBs_1950 ~v0 v1 v2 v3 v4 = du_keepBs_1950 v1 v2 v3 v4
du_keepBs_1950 ::
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_keepBs_1950 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v2 v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v4))
                   (coe
                      du_relK_1918 (coe v0)
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4))))
                (coe
                   du_keepBs_1950 (coe v0) (coe v1)
                   (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5)))
             (coe
                du_keepBs_1950 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.dropR
d_dropR_1968 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_dropR_1968 ~v0 v1 v2 v3 = du_dropR_1968 v1 v2 v3
du_dropR_1968 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_dropR_1968 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_relK_1918 (coe du_below_1908 (coe v2)) (coe v0))
      (coe
         du_keepBs_1950 (coe du_below_1908 (coe v2)) (coe v2)
         (coe (0 :: Integer)) (coe v1))
-- Once.LinCore.VCode.Compile.Simplify.simpEB
d_simpEB_1976 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_simpEB_1976 ~v0 v1 = du_simpEB_1976 v1
du_simpEB_1976 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_simpEB_1976 v0
  = coe
      du_dropR_1968
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v0))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v0))
      (coe
         du_reach_746
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v0))
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v0)))
-- Once.LinCore.VCode.Compile.Simplify.litFs
d_litFs_1980 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_litFs_1980 ~v0 v1 v2 = du_litFs_1980 v1 v2
du_litFs_1980 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_litFs_1980 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0))
      (coe
         du_litK_610 (coe v1)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v2 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2))
                 (coe
                    du_litK_610 (coe v1)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0))
-- Once.LinCore.VCode.Compile.Simplify.litF
d_litF_1988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_litF_1988 ~v0 v1 = du_litF_1988 v1
du_litF_1988 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_litF_1988 v0
  = coe
      du_litFs_1980 (coe v0)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_usesK_348
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v1 ->
                  coe
                    du_usesK_348
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))))
-- Once.LinCore.VCode.Compile.Simplify.simpH
d_simpH_1994 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_simpH_1994 ~v0 v1 v2 = du_simpH_1994 v1 v2
du_simpH_1994 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_simpH_1994 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0))
-- Once.LinCore.VCode.Compile.Simplify.maxL
d_maxL_2000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_maxL_2000 ~v0 = du_maxL_2000
du_maxL_2000 :: [Integer] -> Integer
du_maxL_2000
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe MAlonzo.Code.Data.Nat.Base.d__'8852'__208)
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Compile.Simplify.maxK
d_maxK_2002 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_maxK_2002 ~v0 v1 = du_maxK_2002 v1
du_maxK_2002 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_maxK_2002 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
      (coe du_maxL_2000 (coe du_usesK_348 (coe v0)))
      (coe du_maxL_2000 (coe du_defsK_830 (coe v0)))
-- Once.LinCore.VCode.Compile.Simplify.maxF
d_maxF_2006 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_maxF_2006 ~v0 v1 = du_maxF_2006 v1
du_maxF_2006 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_maxF_2006 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8852'__208
         (coe
            du_maxL_2000
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)))
         (coe
            du_maxK_2002
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0))))
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v1 ->
               MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                 (coe
                    MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                    (coe
                       du_maxL_2000
                       (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v1)))
                    (coe
                       du_maxK_2002
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1))))))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)))
-- Once.LinCore.VCode.Compile.Simplify.simpG
d_simpG_2014 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_simpG_2014 v0 v1
  = coe
      du_simpH_1994 (coe v1)
      (coe
         du_simpEB_1976
         (coe
            d_rounds_1408 (coe v0)
            (coe addInt (coe (1 :: Integer)) (coe du_maxF_2006 (coe v1)))
            (coe
               addInt (coe (1 :: Integer))
               (coe
                  MAlonzo.Code.Data.List.Base.du_length_268
                  (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1))))
            (coe
               d_specEB_1712 (coe v0)
               (coe
                  du_simpEB_1976
                  (coe
                     d_rounds_1408 (coe v0)
                     (coe addInt (coe (1 :: Integer)) (coe du_maxF_2006 (coe v1)))
                     (coe
                        addInt (coe (1 :: Integer))
                        (coe
                           MAlonzo.Code.Data.List.Base.du_length_268
                           (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1))))
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                        (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1))))))))
-- Once.LinCore.VCode.Compile.Simplify.plainR
d_plainR_2018 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_plainR_2018 ~v0 v1 = du_plainR_2018 v1
du_plainR_2018 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_plainR_2018 v0
  = let v1 = coe du_pureT_760 (coe v0) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.skipR
d_skipR_2038 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_skipR_2038 ~v0 v1 v2 = du_skipR_2038 v1 v2
du_skipR_2038 ::
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_skipR_2038 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_plainR_2018 (coe v1))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v0
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_350
                  (coe v1))))
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v0
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_352
                  (coe v1)))))
-- Once.LinCore.VCode.Compile.Simplify.consR
d_consR_2044 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_consR_2044 ~v0 v1 v2 = du_consR_2044 v1 v2
du_consR_2044 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_consR_2044 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v0)
                (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.readsI
d_readsI_2052 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_readsI_2052 ~v0 v1 v2 = du_readsI_2052 v1 v2
du_readsI_2052 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_readsI_2052 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v2)
             (coe v0 v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v2)
             (coe v0 v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v0 v2)
             (coe v3) (coe v0 v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 (coe v2)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v3))
             (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 (coe v2)
             (coe v0 v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 (coe v2)
             (coe v0 v3)
      _ -> coe v1
-- Once.LinCore.VCode.Compile.Simplify.readAs
d_readAs_2100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_readAs_2100 ~v0 v1 v2 v3 = du_readAs_2100 v1 v2 v3
du_readAs_2100 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_readAs_2100 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v0
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_352
                      (coe v3)))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v1
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_352
                      (coe v3))))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                (coe
                   du_readsI_2052
                   (coe
                      (\ v5 ->
                         coe
                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                           (coe eqInt (coe v5) (coe v0)) (coe v1) (coe v5)))
                   (coe v3))
                (coe v4))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                (coe
                   du_readsI_2052
                   (coe
                      (\ v5 ->
                         coe
                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                           (coe eqInt (coe v5) (coe v0)) (coe v1) (coe v5)))
                   (coe v3))
                (coe du_readAs_2100 (coe v0) (coe v1) (coe v4)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v3)
             (coe
                MAlonzo.Code.Data.List.Base.du_map_22
                (coe
                   (\ v5 ->
                      coe
                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                        (coe eqInt (coe v5) (coe v0)) (coe v1) (coe v5)))
                (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v3) (coe v0)) (coe v1) (coe v3))
             (coe v4)
             (coe
                MAlonzo.Code.Data.List.Base.du_map_22
                (coe
                   (\ v8 ->
                      coe
                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                        (coe eqInt (coe v8) (coe v0)) (coe v1) (coe v8)))
                (coe v5))
             (coe v6)
             (coe
                MAlonzo.Code.Data.List.Base.du_map_22
                (coe
                   (\ v8 ->
                      coe
                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                        (coe eqInt (coe v8) (coe v0)) (coe v1) (coe v8)))
                (coe v7))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206
             (coe
                MAlonzo.Code.Data.List.Base.du_map_22
                (coe
                   (\ v4 ->
                      coe
                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                        (coe eqInt (coe v4) (coe v0)) (coe v1) (coe v4)))
                (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.allocR
d_allocR_2154 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_allocR_2154 ~v0 v1 v2 v3 = du_allocR_2154 v1 v2 v3
du_allocR_2154 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_allocR_2154 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> let v5
                 = coe
                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                     (coe du_skipR_2038 (coe v0) (coe v3))
                     (coe
                        du_consR_2044 (coe v3)
                        (coe du_allocR_2154 (coe v0) (coe v1) (coe v4)))
                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) in
           coe
             (case coe v3 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe eqInt (coe v1) (coe v7))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v6) (coe v0))
                             (coe du_readAs_2100 (coe v6) (coe v0) (coe v4))))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                _ -> coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v3 v4
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.lenK
d_lenK_2206 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_lenK_2206 ~v0 v1 = du_lenK_2206 v1
du_lenK_2206 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_lenK_2206 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> coe addInt (coe (1 :: Integer)) (coe du_lenK_2206 (coe v3))
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.reuseN
d_reuseN_2214 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_reuseN_2214 v0 v1 v2
  = case coe v1 of
      0 -> coe v2
      _ -> let v3 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v4 v5
                  -> let v6
                           = coe
                               MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v4)
                               (coe d_reuseN_2214 (coe v0) (coe v3) (coe v5)) in
                     coe
                       (case coe v4 of
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v7 v8
                            -> coe
                                 d_reuseF1_2216 (coe v0) (coe v3) (coe v7) (coe v8) (coe v5)
                                 (coe du_allocR_2154 (coe v7) (coe v8) (coe v5))
                          _ -> coe v6)
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v4 v5 -> coe v2
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v4 v5 v6 v7 v8
                  -> coe v2
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v4 -> coe v2
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v2
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Compile.Simplify.reuseF1
d_reuseF1_2216 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_reuseF1_2216 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe d_reuseN_2214 (coe v0) (coe v1) (coe v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 (coe v2)
                (coe v3))
             (coe d_reuseN_2214 (coe v0) (coe v1) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.reuseK
d_reuseK_2276 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_reuseK_2276 v0 v1
  = coe
      d_reuseN_2214 (coe v0)
      (coe addInt (coe (1 :: Integer)) (coe du_lenK_2206 (coe v1)))
      (coe v1)
-- Once.LinCore.VCode.Compile.Simplify.reuseF
d_reuseF_2280 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_reuseF_2280 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v1))
      (coe
         d_reuseK_2276 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v2 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2))
                 (coe
                    d_reuseK_2276 (coe v0)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v1))
-- Once.LinCore.VCode.Compile.Simplify.zfuseK
d_zfuseK_2286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_zfuseK_2286 ~v0 v1 = du_zfuseK_2286 v1
du_zfuseK_2286 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_zfuseK_2286 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> let v3
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
                     (coe du_zfuseK_2286 (coe v2)) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v4 v5
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v6 v7
                         -> case coe v6 of
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v8 v9
                                -> coe
                                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                     (coe eqInt (coe v4) (coe v9))
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                        (coe v1)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                           (coe
                                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106
                                              (coe v8) (coe v5))
                                           (coe du_zfuseK_2286 (coe v7))))
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                        (coe v1) (coe du_zfuseK_2286 (coe v2)))
                              _ -> coe v3
                       _ -> coe v3
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v4 v5
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v6 v7 v8 v9 v10
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                              (coe eqInt (coe v4) (coe v6))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v5)
                                    (coe v9) (coe v10) (coe v7) (coe v8)))
                              (coe v0)
                       _ -> coe v3
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2 -> coe v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1 -> coe v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.zfuseF
d_zfuseF_2332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_zfuseF_2332 ~v0 v1 = du_zfuseF_2332 v1
du_zfuseF_2332 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_zfuseF_2332 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0))
      (coe
         du_zfuseK_2286
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v1 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v1))
                 (coe
                    du_zfuseK_2286
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1)))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0))
-- Once.LinCore.VCode.Compile.Simplify.simpF
d_simpF_2338 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_simpF_2338 v0 v1
  = coe d_simpG_2014 (coe v0) (coe du_litF_1988 (coe v1))
