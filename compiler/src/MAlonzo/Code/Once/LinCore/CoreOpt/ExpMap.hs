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

module MAlonzo.Code.Once.LinCore.CoreOpt.ExpMap where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.KnownTag
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.CoreOpt.ExpMap._.Cx
d_Cx_42 a0 = ()
-- Once.LinCore.CoreOpt.ExpMap._.Gd
d_Gd_52 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> ()
d_Gd_52 = erased
-- Once.LinCore.CoreOpt.ExpMap._.Gr
d_Gr_54 a0 = ()
-- Once.LinCore.CoreOpt.ExpMap._.Kd
d_Kd_62 a0 = ()
-- Once.LinCore.CoreOpt.ExpMap._.LTm
d_LTm_74 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LTm_74 = erased
-- Once.LinCore.CoreOpt.ExpMap._.LTy
d_LTy_76 a0 = ()
-- Once.LinCore.CoreOpt.ExpMap._.Own
d_Own_96 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.CoreOpt.ExpMap._.Tm
d_Tm_106 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.ExpMap._.Fd
d_Fd_784 a0 a1 a2 a3 a4 a5 a6 a7 = ()
-- Once.LinCore.CoreOpt.ExpMap._.Pos
d_Pos_786 a0 a1 a2 = ()
-- Once.LinCore.CoreOpt.ExpMap.Mp
d_Mp_832 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
data T_Mp_832
  = C_mp'45'ev_842 | C_mp'45'lift_856 T_Mp_832 |
    C_mp'45'pre_870 T_Mp_832
-- Once.LinCore.CoreOpt.ExpMap.MpV
d_MpV_882 a0 a1 a2 a3 a4 a5 a6 = ()
newtype T_MpV_882 = C_mpv_900 T_Mp_832
-- Once.LinCore.CoreOpt.ExpMap.mpL
d_mpL_918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 ->
  Maybe T_MpV_882 -> Maybe T_MpV_882
d_mpL_918 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 = du_mpL_918 v9
du_mpL_918 :: Maybe T_MpV_882 -> Maybe T_MpV_882
du_mpL_918 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_mpv_900 v9
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe C_mpv_900 (coe C_mp'45'lift_856 v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.ExpMap.mpP
d_mpP_938 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 ->
  Maybe T_MpV_882 -> Maybe T_MpV_882
d_mpP_938 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 = du_mpP_938 v9
du_mpP_938 :: Maybe T_MpV_882 -> Maybe T_MpV_882
du_mpP_938 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_mpv_900 v9
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe C_mpv_900 (coe C_mp'45'pre_870 v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.ExpMap.mp?
d_mp'63'_954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 -> Maybe T_MpV_882
d_mp'63'_954 ~v0 ~v1 v2 ~v3 ~v4 v5 v6 = du_mp'63'_954 v2 v5 v6
du_mp'63'_954 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 -> Maybe T_MpV_882
du_mp'63'_954 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'ev_2108
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v7 v8 v9 v10
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe C_mpv_900 (coe C_mp'45'ev_842))
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'lift_2198 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v12 v15 v16
                  -> case coe v15 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v20
                         -> coe du_mpL_918 (coe du_mp'63'_954 (coe v0) (coe v16) (coe v10))
                       _ -> coe v3
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'pre_2212 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v12 v15 v16
                  -> case coe v16 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v20
                         -> coe du_mpP_938 (coe du_mp'63'_954 (coe v0) (coe v15) (coe v10))
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.ExpMap.mpSub
d_mpSub_980 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 ->
  T_Mp_832 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_mpSub_980 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11
  = du_mpSub_980 v7 v8 v9 v10 v11
du_mpSub_980 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 ->
  T_Mp_832 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_mpSub_980 v0 v1 v2 v3 v4
  = case coe v3 of
      C_mp'45'ev_842 -> coe v4
      C_mp'45'lift_856 v11
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v13 v16 v17
               -> case coe v16 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v21
                      -> case coe v2 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'lift_2198 v28
                             -> coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v13 v21
                                  (coe du_mpSub_980 (coe v0) (coe v17) (coe v28) (coe v11) (coe v4))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_mp'45'pre_870 v11
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v13 v16 v17
               -> case coe v17 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v21
                      -> case coe v2 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'pre_2212 v28
                             -> coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                                     (coe v13))
                                  (coe du_mpSub_980 (coe v0) (coe v16) (coe v28) (coe v11) (coe v4))
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846) v21)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.ExpMap.expG
d_expG_1022 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_expG_1022 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 ~v7 ~v8 v9 v10 v11 v12 v13
            v14
  = du_expG_1022 v5 v6 v9 v10 v11 v12 v13 v14
du_expG_1022 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_expG_1022 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v1
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v6 v8)
             v5
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v2 v3) v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.ExpMap.expB
d_expB_1072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_expB_1072 v0 v1 ~v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_expB_1072 v0 v1 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_expB_1072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_expB_1072 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      du_expG_1022 (coe v3) (coe v4) (coe v7) (coe v8) (coe v9) (coe v10)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.KnownTag.d_kt_1662 (coe v0)
         (coe v1) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v4)
            (coe v5))
         (coe v6) (coe v11))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_gd'63'_1134
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v4)
            (coe v5))
         (coe v6) (coe v2)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.KnownTag.d_kt_1662 (coe v0)
            (coe v1) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v4)
               (coe v5))
            (coe v6) (coe v11)))
-- Once.LinCore.CoreOpt.ExpMap.expO
d_expO_1118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 ->
  T_Mp_832 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_expO_1118 v0 v1 ~v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16 v17
  = du_expO_1118
      v0 v1 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
du_expO_1118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 ->
  T_Mp_832 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_expO_1118 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  = case coe v15 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v16
        -> coe
             du_expB_1072 (coe v0) (coe v1) (coe v2)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v3)
                (coe v4) (coe v5))
             (coe v8) (coe v6) (coe v7) (coe v9) (coe v10) (coe v13) (coe v14)
             (coe du_mpSub_980 (coe v8) (coe v9) (coe v11) (coe v12) (coe v16))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v3)
                (coe v4) (coe v5))
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v9 v10) v13
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.ExpMap.expMap
d_expMap_1164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 ->
  Maybe T_MpV_882 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.T_Fd_1712 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_expMap_1164 v0 v1 ~v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_expMap_1164 v0 v1 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_expMap_1164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 ->
  Maybe T_MpV_882 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.T_Fd_1712 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_expMap_1164 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = case coe v11 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v13
        -> case coe v13 of
             C_mpv_900 v21
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v22 v23 v24 v25
                      -> case coe v12 of
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v26
                             -> coe
                                  du_expO_1118 (coe v0) (coe v1) (coe v3) (coe v23) (coe v24)
                                  (coe v25) (coe v5) (coe v6)
                                  (coe
                                     MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.du_put_1162
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                        (coe v23) (coe v24) (coe v25))
                                     (coe
                                        MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.C_here_1140)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.du_fdX_1822
                                        (coe v2)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                           (coe v23) (coe v24) (coe v25))
                                        (coe v9)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.C_here_1140)
                                        (coe v26)))
                                  (coe v7) (coe v8) (coe v10) (coe v21) (coe v9)
                                  (coe
                                     MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.du_enTm_1102
                                     (coe
                                        MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.du_fdRest_1862
                                        (coe v2)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                           (coe v23) (coe v24) (coe v25))
                                        (coe v9)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.C_here_1140)
                                        (coe v26)))
                                  (coe
                                     MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.du_fdOne'63'_1978
                                     (coe v2)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                        (coe v23) (coe v24) (coe v25))
                                     (coe v23) (coe v24) (coe v25) (coe v9)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.C_here_1140)
                                     (coe v26))
                           MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                             -> coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                     (coe v23) (coe v24) (coe v25))
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v7 v8) v9
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v7 v8) v9
      _ -> MAlonzo.RTE.mazUnreachableError
