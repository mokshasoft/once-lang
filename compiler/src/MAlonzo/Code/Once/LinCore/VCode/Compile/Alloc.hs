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

module MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc where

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
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.Alloc._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Alloc._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Alloc._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Alloc._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Alloc._.VBlock.body
d_body_236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_body_236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VBlock.params
d_params_238 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 -> [AgdaAny]
d_params_238 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_206 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.blocks
d_blocks_254 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198]
d_blocks_254 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.entry
d_entry_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_entry_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.frame
d_frame_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> Integer
d_frame_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_232 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.name
d_name_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_230 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.params
d_params_262 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> [AgdaAny]
d_params_262 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.retw
d_retw_264 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> Integer
d_retw_264 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_240 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc.memN
d_memN_314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Bool
d_memN_314 ~v0 v1 = du_memN_314 v1
du_memN_314 :: Integer -> [Integer] -> Bool
du_memN_314 v0
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_any_14 (coe eqInt (coe v0))
-- Once.LinCore.VCode.Compile.Alloc.unionN
d_unionN_320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_unionN_320 ~v0 v1 v2 = du_unionN_320 v1 v2
du_unionN_320 :: [Integer] -> [Integer] -> [Integer]
du_unionN_320 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v2 v3 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe du_memN_314 v2 v3) (coe v3)
              (coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v3))))
      (coe v1) (coe v0)
-- Once.LinCore.VCode.Compile.Alloc.minusN
d_minusN_330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_minusN_330 ~v0 v1 v2 = du_minusN_330 v1 v2
du_minusN_330 :: [Integer] -> [Integer] -> [Integer]
du_minusN_330 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (\ v2 ->
         MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_314 v2 v1))
      v0
-- Once.LinCore.VCode.Compile.Alloc.useI
d_useI_338 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_useI_338 ~v0 v1 = du_useI_338 v1
du_useI_338 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_useI_338 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v1 v2 v3 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v1 v2 v3
        -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v1 v2 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfits_170
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.defI
d_defI_340 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_defI_340 ~v0 v1 = du_defI_340 v1
du_defI_340 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_defI_340 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v1 v2 v3 -> coe v3
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v1 v2 v3
        -> coe v3
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v1 v2 v3 v4
        -> coe v4
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfits_170
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.copyOf
d_copyOf_542 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_copyOf_542 ~v0 v1 = du_copyOf_542 v1
du_copyOf_542 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_copyOf_542 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Alloc.Edges
d_Edges_550 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Edges_550 = erased
-- Once.LinCore.VCode.Compile.Alloc.pairs
d_pairs_552 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairs_552 ~v0 v1 v2 = du_pairs_552 v1 v2
du_pairs_552 ::
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairs_552 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Data.List.Base.du_concatMap_246
              (coe
                 (\ v3 ->
                    coe
                      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                      (coe eqInt (coe v2) (coe v3))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                      (coe
                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3))
                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
              (coe v1)))
      (coe v0)
-- Once.LinCore.VCode.Compile.Alloc.Quiet
d_Quiet_562 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Quiet_562 = erased
-- Once.LinCore.VCode.Compile.Alloc.loud
d_loud_564 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool
d_loud_564 ~v0 ~v1 ~v2 = du_loud_564
du_loud_564 :: Bool
du_loud_564 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
-- Once.LinCore.VCode.Compile.Alloc.Walk.jlive
d_jlive_574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
d_jlive_574 ~v0 ~v1 v2 v3 v4 v5 = du_jlive_574 v2 v3 v4 v5
du_jlive_574 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
du_jlive_574 v0 v1 v2 v3
  = coe
      du_unionN_320 (coe v3) (coe du_minusN_330 (coe v0 v2) (coe v1 v2))
-- Once.LinCore.VCode.Compile.Alloc.Walk.atCall
d_atCall_580 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [Integer] -> [Integer]
d_atCall_580 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_atCall_580 v4 v5
du_atCall_580 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [Integer] -> [Integer]
du_atCall_580 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v3 v4 v5
           -> coe du_minusN_330 (coe v1) (coe v5)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v3 v4 v5 v6
           -> coe du_minusN_330 (coe v1) (coe v6)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Alloc.Walk.atSig
d_atSig_604 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [Integer] -> [Integer]
d_atSig_604 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_atSig_604 v4 v5 v6
du_atSig_604 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [Integer] -> [Integer]
du_atSig_604 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Bool.C_false_8
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v4 v5 v6
                  -> coe du_minusN_330 (coe v2) (coe v6)
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.VCode.Compile.Alloc.Walk.walkI
d_walkI_620 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walkI_620 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_walkI_620 v4 v5 v6
du_walkI_620 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walkI_620 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> case coe v6 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              du_unionN_320 (coe du_useI_338 (coe v1))
                              (coe du_minusN_330 (coe v3) (coe du_defI_340 (coe v1))))
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_pairs_552 (coe du_defI_340 (coe v1))
                                    (coe du_minusN_330 (coe v3) (coe du_copyOf_542 (coe v1))))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                    (coe
                                       du_pairs_552 (coe du_defI_340 (coe v1))
                                       (coe du_defI_340 (coe v1)))
                                    (coe v5)))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                 (coe du_unionN_320 (coe du_atCall_580 (coe v1) (coe v3)) (coe v7))
                                 (coe
                                    du_unionN_320 (coe du_atSig_604 (coe v0) (coe v1) (coe v3))
                                    (coe v8))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Walk.walkQ
d_walkQ_634 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walkQ_634 ~v0 v1 v2 v3 v4 v5 = du_walkQ_634 v1 v2 v3 v4 v5
du_walkQ_634 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walkQ_634 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v5 v6
        -> coe
             du_walkI_620 (coe v3) (coe v5)
             (coe
                du_walkQ_634 (coe v0) (coe v1) (coe v2)
                (coe
                   v0 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5)) v6)
                (coe v6))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_jlive_574 (coe v1) (coe v2) (coe v5) (coe v6))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v5 v6 v7 v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_unionN_320
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe
                   du_unionN_320
                   (coe du_jlive_574 (coe v1) (coe v2) (coe v6) (coe v7))
                   (coe du_jlive_574 (coe v1) (coe v2) (coe v8) (coe v9))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Walk.walk3
d_walk3_666 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walk3_666 ~v0 v1 v2 v3 v4 = du_walk3_666 v1 v2 v3 v4
du_walk3_666 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walk3_666 v0 v1 v2 v3
  = coe
      du_walkQ_634 (coe v0) (coe v1) (coe v2)
      (coe v0 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) v3)
      (coe v3)
-- Once.LinCore.VCode.Compile.Alloc.Walk.walk
d_walk_670 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walk_670 ~v0 v1 v2 v3 v4 = du_walk_670 v1 v2 v3 v4
du_walk_670 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walk_670 v0 v1 v2 v3
  = coe
      du_liveOf_678
      (coe du_walk3_666 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.LinCore.VCode.Compile.Alloc.Walk._.liveOf
d_liveOf_678 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_liveOf_678 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_liveOf_678 v5
du_liveOf_678 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_liveOf_678 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Walk.cross
d_cross_684 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
d_cross_684 ~v0 v1 v2 v3 v4 = du_cross_684 v1 v2 v3 v4
du_cross_684 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
du_cross_684 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe du_walk3_666 (coe v0) (coe v1) (coe v2) (coe v3))))
-- Once.LinCore.VCode.Compile.Alloc.Walk.xcross
d_xcross_688 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
d_xcross_688 ~v0 v1 v2 v3 v4 = du_xcross_688 v1 v2 v3 v4
du_xcross_688 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
du_xcross_688 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe du_walk3_666 (coe v0) (coe v1) (coe v2) (coe v3))))
-- Once.LinCore.VCode.Compile.Alloc.blockAt
d_blockAt_692 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198
d_blockAt_692 ~v0 v1 v2 = du_blockAt_692 v1 v2
du_blockAt_692 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198
du_blockAt_692 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_blockAt_692 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.lookupL
d_lookupL_706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [[Integer]] -> Integer -> [Integer]
d_lookupL_706 ~v0 v1 v2 = du_lookupL_706 v1 v2
du_lookupL_706 :: [[Integer]] -> Integer -> [Integer]
du_lookupL_706 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             0 -> coe v2
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_lookupL_706 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.paramsOf
d_paramsOf_720 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Integer -> [Integer]
d_paramsOf_720 ~v0 v1 v2 = du_paramsOf_720 v1 v2
du_paramsOf_720 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Integer -> [Integer]
du_paramsOf_720 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_206 (coe v2))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe du_blockAt_692 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Alloc.eqN
d_eqN_726 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_eqN_726 ~v0 v1 v2 = du_eqN_726 v1 v2
du_eqN_726 :: [Integer] -> [Integer] -> Bool
du_eqN_726 v0 v1
  = case coe v0 of
      []
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             (:) v2 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v2 v3
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe eqInt (coe v2) (coe v4)) (coe du_eqN_726 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.eqL
d_eqL_736 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [[Integer]] -> [[Integer]] -> Bool
d_eqL_736 ~v0 v1 v2 = du_eqL_736 v1 v2
du_eqL_736 :: [[Integer]] -> [[Integer]] -> Bool
du_eqL_736 v0 v1
  = case coe v0 of
      []
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             (:) v2 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v2 v3
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe du_eqN_726 (coe v2) (coe v4))
                    (coe du_eqL_736 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.liveIns
d_liveIns_746 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Integer -> [[Integer]] -> [[Integer]]
d_liveIns_746 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                du_nextOr_762 (coe v0) (coe v1) (coe v4) (coe v3)
                (coe
                   MAlonzo.Code.Data.List.Base.du_map_22
                   (coe
                      (\ v5 ->
                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                           (coe
                              du_walk_670 (\ v6 v7 -> coe du_loud_564)
                              (coe du_lookupL_706 (coe v3)) (coe du_paramsOf_720 (coe v1))
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v5)))))
                   (coe v1)))
-- Once.LinCore.VCode.Compile.Alloc._.nextOr
d_nextOr_762 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Integer ->
  [[Integer]] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Integer -> [[Integer]] -> [[Integer]] -> [[Integer]]
d_nextOr_762 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7
  = du_nextOr_762 v0 v4 v5 v6 v7
du_nextOr_762 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Integer -> [[Integer]] -> [[Integer]] -> [[Integer]]
du_nextOr_762 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_eqL_736 (coe v3) (coe v4)) (coe v4)
      (coe d_liveIns_746 (coe v0) (coe v1) (coe v2) (coe v4))
-- Once.LinCore.VCode.Compile.Alloc.copyPair
d_copyPair_774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_copyPair_774 ~v0 v1 = du_copyPair_774 v1
du_copyPair_774 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_copyPair_774 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
           -> case coe v3 of
                (:) v5 v6
                  -> case coe v4 of
                       (:) v7 v8
                         -> case coe v8 of
                              []
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7)
                                        (coe v5))
                                     (coe v8)
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Alloc.zipP
d_zipP_790 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_zipP_790 ~v0 v1 v2 = du_zipP_790 v1 v2
du_zipP_790 ::
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_zipP_790 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             [] -> coe v1
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v4))
                    (coe du_zipP_790 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.movesC
d_movesC_806 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_movesC_806 ~v0 v1 v2 = du_movesC_806 v1 v2
du_movesC_806 ::
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_movesC_806 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_copyPair_774 (coe v2))
             (coe du_movesC_806 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v2 v3
        -> coe du_zipP_790 (coe v3) (coe v0 v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_zipP_790 (coe v4) (coe v0 v3))
             (coe du_zipP_790 (coe v6) (coe v0 v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.namesC
d_namesC_838 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
d_namesC_838 ~v0 v1 = du_namesC_838 v1
du_namesC_838 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
du_namesC_838 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v1 v2
        -> coe
             du_unionN_320 (coe du_useI_338 (coe v1))
             (coe
                du_unionN_320 (coe du_defI_340 (coe v1))
                (coe du_namesC_838 (coe v2)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v1 v2 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v1 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph
d_Graph_860 a0 = ()
data T_Graph_860
  = C_graph_882 [Integer] [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
                [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] [Integer] [Integer]
-- Once.LinCore.VCode.Compile.Alloc.Graph.names
d_names_872 :: T_Graph_860 -> [Integer]
d_names_872 v0
  = case coe v0 of
      C_graph_882 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph.confl
d_confl_874 ::
  T_Graph_860 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_confl_874 v0
  = case coe v0 of
      C_graph_882 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph.moves
d_moves_876 ::
  T_Graph_860 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_moves_876 v0
  = case coe v0 of
      C_graph_882 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph.cross
d_cross_878 :: T_Graph_860 -> [Integer]
d_cross_878 v0
  = case coe v0 of
      C_graph_882 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph.xcross
d_xcross_880 :: T_Graph_860 -> [Integer]
d_xcross_880 v0
  = case coe v0 of
      C_graph_882 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.blkG
d_blkG_884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blkG_884 ~v0 v1 v2 v3 v4 = du_blkG_884 v1 v2 v3 v4
du_blkG_884 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_blkG_884 v0 v1 v2 v3
  = case coe v3 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v3))
      (:) v4 v5
        -> coe
             du_blkStep_906 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe
                du_walk_670 (\ v6 v7 -> coe du_loud_564) (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v4)))
             (coe
                du_blkG_884 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc._.blkStep
d_blkStep_906 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blkStep_906 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10 v11
  = du_blkStep_906 v6 v7 v8 v9 v10 v11
du_blkStep_906 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_blkStep_906 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> case coe v9 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_pairs_552
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_206 (coe v3))
                                 (coe v0 v2))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_pairs_552
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_206 (coe v3))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_206
                                       (coe v3)))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v7)
                                    (coe v8))))
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_movesC_806 (coe v1)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v3)))
                                 (coe v10))
                              (coe
                                 du_unionN_320
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_206 (coe v3))
                                 (coe
                                    du_unionN_320
                                    (coe
                                       du_namesC_838
                                       (coe
                                          MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208
                                          (coe v3)))
                                    (coe v11))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.livesF
d_livesF_924 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> [[Integer]]
d_livesF_924 v0 v1
  = coe
      d_liveIns_746 (coe v0)
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v1))
      (coe
         addInt
         (coe
            addInt (coe (2 :: Integer))
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v1))))
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v1))))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe (\ v2 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v1)))
-- Once.LinCore.VCode.Compile.Alloc.graphOf
d_graphOf_932 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> T_Graph_860
d_graphOf_932 v0 v1 v2
  = coe
      du_graphL_976 (coe v1) (coe v2)
      (coe d_livesF_924 (coe v0) (coe v2))
-- Once.LinCore.VCode.Compile.Alloc._.graphW
d_graphW_942 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Graph_860
d_graphW_942 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_graphW_942 v1 v3 v4 v5 v6 v7
du_graphW_942 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Graph_860
du_graphW_942 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> case coe v9 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                      -> coe
                           C_graph_882
                           (coe
                              du_unionN_320
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234 (coe v1))
                              (coe
                                 du_unionN_320
                                 (coe
                                    du_namesC_838
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v1)))
                                 (coe v11)))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_pairs_552
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234 (coe v1))
                                 (coe v6))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_pairs_552
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234 (coe v1))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234
                                       (coe v1)))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v7)
                                    (coe v8))))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_movesC_806 (coe v3)
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v1)))
                              (coe v10))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_foldr_216
                              (coe
                                 (\ v12 ->
                                    coe
                                      du_unionN_320
                                      (coe
                                         du_cross_684 (\ v13 v14 -> coe du_loud_564) (coe v2)
                                         (coe v3)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208
                                            (coe v12)))))
                              (coe
                                 du_cross_684 (\ v12 v13 -> coe du_loud_564) (coe v2) (coe v3)
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v1)))
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v1)))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_foldr_216
                              (coe
                                 (\ v12 ->
                                    coe
                                      du_unionN_320
                                      (coe
                                         du_xcross_688 (coe v0) (coe v2) (coe v3)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208
                                            (coe v12)))))
                              (coe
                                 du_xcross_688 (coe v0) (coe v2) (coe v3)
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v1)))
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v1)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc._.graphP
d_graphP_968 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  (Integer -> [Integer]) -> (Integer -> [Integer]) -> T_Graph_860
d_graphP_968 ~v0 v1 ~v2 v3 v4 v5 = du_graphP_968 v1 v3 v4 v5
du_graphP_968 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  (Integer -> [Integer]) -> (Integer -> [Integer]) -> T_Graph_860
du_graphP_968 v0 v1 v2 v3
  = coe
      du_graphW_942 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         du_walk_670 (\ v4 v5 -> coe du_loud_564) (coe v2) (coe v3)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v1)))
      (coe
         du_blkG_884 (coe v2) (coe v3) (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v1)))
-- Once.LinCore.VCode.Compile.Alloc._.graphL
d_graphL_976 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  [[Integer]] -> T_Graph_860
d_graphL_976 ~v0 v1 ~v2 v3 v4 = du_graphL_976 v1 v3 v4
du_graphL_976 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  [[Integer]] -> T_Graph_860
du_graphL_976 v0 v1 v2
  = coe
      du_graphP_968 (coe v0) (coe v1) (coe du_lookupL_706 (coe v2))
      (coe
         du_paramsOf_720
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v1)))
-- Once.LinCore.VCode.Compile.Alloc.Col
d_Col_982 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Col_982 = erased
-- Once.LinCore.VCode.Compile.Alloc.colOf
d_colOf_984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe Integer
d_colOf_984 ~v0 v1 v2 = du_colOf_984 v1 v2
du_colOf_984 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe Integer
du_colOf_984 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v4) (coe v1))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                    (coe du_colOf_984 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.ends
d_ends_996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
d_ends_996 ~v0 v1 v2 = du_ends_996 v1 v2
du_ends_996 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
du_ends_996 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe
                 eqInt (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                 (coe v1))
              (coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
              (coe
                 MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                 (coe
                    eqInt (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
                    (coe v1))
                 (coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      (coe v0)
-- Once.LinCore.VCode.Compile.Alloc.colours
d_colours_1004 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Integer] -> [Integer]
d_colours_1004 ~v0 v1 v2 = du_colours_1004 v1 v2
du_colours_1004 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Integer] -> [Integer]
du_colours_1004 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v4 ->
                coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                  (coe du_colours_1004 (coe v0) (coe v3)))
             (coe du_colours_1004 (coe v0) (coe v3))
             (coe du_colOf_984 (coe v0) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.leastFree
d_leastFree_1016 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_leastFree_1016 ~v0 v1 = du_leastFree_1016 v1
du_leastFree_1016 :: [Integer] -> Integer
du_leastFree_1016 v0
  = coe
      du_go_1024 (coe v0) (coe (0 :: Integer))
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v0))
-- Once.LinCore.VCode.Compile.Alloc._.go
d_go_1024 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Integer -> Integer
d_go_1024 ~v0 v1 v2 v3 = du_go_1024 v1 v2 v3
du_go_1024 :: [Integer] -> Integer -> Integer -> Integer
du_go_1024 v0 v1 v2
  = case coe v2 of
      0 -> coe v1
      _ -> let v3 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_memN_314 v1 v0)
                (coe
                   du_go_1024 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                   (coe v3))
                (coe v1))
-- Once.LinCore.VCode.Compile.Alloc.pickFree
d_pickFree_1032 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> [Integer] -> Integer
d_pickFree_1032 ~v0 v1 v2 v3 = du_pickFree_1032 v1 v2 v3
du_pickFree_1032 :: Integer -> [Integer] -> [Integer] -> Integer
du_pickFree_1032 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         ltInt
         (coe
            du_leastFree_1016
            (coe
               MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v1) (coe v2)))
         (coe v0))
      (coe
         du_leastFree_1016
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v1) (coe v2)))
      (coe du_leastFree_1016 (coe v1))
-- Once.LinCore.VCode.Compile.Alloc.pick
d_pick_1040 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> [Integer] -> [Integer] -> Integer
d_pick_1040 ~v0 v1 v2 v3 v4 = du_pick_1040 v1 v2 v3 v4
du_pick_1040 ::
  Integer -> [Integer] -> [Integer] -> [Integer] -> Integer
du_pick_1040 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe du_pickFree_1032 (coe v0) (coe v1) (coe v2)
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_memN_314 v4 v1)
             (coe du_pick_1040 (coe v0) (coe v1) (coe v2) (coe v5)) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.wantM
d_wantM_1058 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_860 -> [Integer] -> Integer -> [Integer]
d_wantM_1058 ~v0 v1 v2 v3 v4 = du_wantM_1058 v1 v2 v3 v4
du_wantM_1058 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_860 -> [Integer] -> Integer -> [Integer]
du_wantM_1058 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_memN_314 v3 v2)
      (coe
         MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
         (\ v4 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            du_colours_1004 (coe v0)
            (coe du_ends_996 (coe d_moves_876 (coe v1)) (coe v3)))
         (coe du_colOf_984 (coe v0) (coe v3)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Compile.Alloc.wanted
d_wanted_1070 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_860 -> [Integer] -> Integer -> [Integer]
d_wanted_1070 ~v0 v1 v2 v3 v4 = du_wanted_1070 v1 v2 v3 v4
du_wanted_1070 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_860 -> [Integer] -> Integer -> [Integer]
du_wanted_1070 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe du_wantM_1058 (coe v0) (coe v1) (coe v2))
      (coe du_ends_996 (coe d_confl_874 (coe v1)) (coe v3))
-- Once.LinCore.VCode.Compile.Alloc.colourAll
d_colourAll_1080 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  T_Graph_860 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_colourAll_1080 ~v0 v1 v2 v3 v4 v5 v6
  = du_colourAll_1080 v1 v2 v3 v4 v5 v6
du_colourAll_1080 ::
  Integer ->
  Integer ->
  T_Graph_860 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_colourAll_1080 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      [] -> coe v5
      (:) v6 v7
        -> coe
             du_colourAll_1080 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6)
                   (coe
                      du_pick_1040 (coe v0)
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe
                            du_colours_1004 (coe v5)
                            (coe du_ends_996 (coe d_confl_874 (coe v2)) (coe v6)))
                         (coe
                            MAlonzo.Code.Data.List.Base.du__'43''43'__32
                            (coe
                               MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                               (coe du_memN_314 v6 (d_cross_878 (coe v2)))
                               (coe MAlonzo.Code.Data.List.Base.d_upTo_402 v0)
                               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                            (coe
                               MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                               (coe du_memN_314 v6 (d_xcross_880 (coe v2)))
                               (coe
                                  MAlonzo.Code.Data.List.Base.d_upTo_402
                                  (MAlonzo.Code.Data.Nat.Base.d__'8851'__236 (coe v1) (coe v0)))
                               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                      (coe du_wanted_1070 (coe v5) (coe v2) (coe v3) (coe v6))
                      (coe
                         du_colours_1004 (coe v5)
                         (coe du_ends_996 (coe d_moves_876 (coe v2)) (coe v6)))))
                (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.succsC
d_succsC_1110 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
d_succsC_1110 ~v0 v1 = du_succsC_1110 v1
du_succsC_1110 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
du_succsC_1110 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v1 v2
        -> coe du_succsC_1110 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.succsOf
d_succsOf_1132 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Integer -> [Integer]
d_succsOf_1132 ~v0 v1 v2 = du_succsOf_1132 v1 v2
du_succsOf_1132 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Integer -> [Integer]
du_succsOf_1132 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         coe
           du_succsC_1110
           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v2)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe du_blockAt_692 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Alloc.backE
d_backE_1140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_backE_1140 ~v0 v1 v2 v3 v4 v5 = du_backE_1140 v1 v2 v3 v4 v5
du_backE_1140 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_backE_1140 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8744'__30
         (coe
            MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v3) (coe v2))
         (coe
            MAlonzo.Code.Data.Bool.ListAction.du_any_14
            (coe
               (\ v5 ->
                  MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v5) (coe v2)))
            (coe v0 v3)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1 v3) (coe v4))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Alloc.cat2
d_cat2_1154 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cat2_1154 ~v0 v1 v2 = du_cat2_1154 v1 v2
du_cat2_1154 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cat2_1154 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v2) (coe v4))
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.backC
d_backC_1164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_backC_1164 ~v0 v1 v2 v3 v4 = du_backC_1164 v1 v2 v3 v4
du_backC_1164 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_backC_1164 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v4 v5
        -> coe du_backC_1164 (coe v0) (coe v1) (coe v2) (coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v4 v5
        -> coe du_backE_1140 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v4 v5 v6 v7 v8
        -> coe
             du_cat2_1154
             (coe du_backE_1140 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6))
             (coe du_backE_1140 (coe v0) (coe v1) (coe v2) (coe v7) (coe v8))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.backF
d_backF_1216 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_backF_1216 ~v0 v1 v2 v3 v4 = du_backF_1216 v1 v2 v3 v4
du_backF_1216 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_backF_1216 v0 v1 v2 v3
  = case coe v3 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v3)
      (:) v4 v5
        -> coe
             du_cat2_1154
             (coe
                du_backC_1164 (coe v0) (coe v1) (coe v2)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v4)))
             (coe
                du_backF_1216 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.backFirst
d_backFirst_1234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [Integer] -> [Integer]
d_backFirst_1234 ~v0 v1 v2 = du_backFirst_1234 v1 v2
du_backFirst_1234 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [Integer] -> [Integer]
du_backFirst_1234 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                (\ v4 -> coe du_memN_314 v4 v2) v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                   (\ v4 ->
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_314 v4 v2))
                        (coe du_memN_314 v4 v3))
                   v1)
                (coe
                   MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                   (\ v4 ->
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_314 v4 v2))
                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_314 v4 v3)))
                   v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.allocF
d_allocF_1248 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocF_1248 v0 v1 v2 v3 v4
  = coe
      du_allocG_1274 (coe v1) (coe v2)
      (coe
         du_backF_1216
         (coe
            du_succsOf_1132
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v4)))
         (coe
            du_paramsOf_720
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v4)))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v4)))
      (coe d_graphOf_932 (coe v0) (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Alloc._.allocC
d_allocC_1262 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocC_1262 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_allocC_1262 v5
du_allocC_1262 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocC_1262 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         (\ v1 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 (\ v2 -> v2)
              (0 :: Integer) (coe du_colOf_984 (coe v0) (coe v1))))
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v1 ->
               MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                 (coe
                    addInt (coe (1 :: Integer))
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))))
         (coe (0 :: Integer)) (coe v0))
-- Once.LinCore.VCode.Compile.Alloc._.allocG
d_allocG_1274 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_Graph_860 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocG_1274 ~v0 v1 v2 ~v3 ~v4 v5 v6 = du_allocG_1274 v1 v2 v5 v6
du_allocG_1274 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_Graph_860 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocG_1274 v0 v1 v2 v3
  = coe
      du_allocC_1262
      (coe
         du_colourAll_1080 (coe v0) (coe v1) (coe v3)
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
         (coe du_backFirst_1234 (coe v2) (coe d_names_872 (coe v3)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
